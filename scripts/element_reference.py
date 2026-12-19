"""Blind paragraph references from the deep corpus and pinned statute texts.

Only structural sources are inputs. This module never imports the extractor or
reads its outputs. Missing keys are abstentions, never implicit negatives.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from build_national_skeleton import load_live_300_complete  # noqa: E402
from parsers import parse_china_law_dir, parse_single_markdown  # noqa: E402

INDEX = ROOT / "reports/national_300_skeleton_index.json"
SOURCE = ROOT / "results/element_reference/source.jsonl"
CORE_SIZE = 1800
FIELDS = ("who", "kind", "cond", "exc", "when", "amt")
# Frozen element-v1 sources from sample(list(candidates(mirror))), before label().
# Reproduce from the pinned mirror when reviewing a change to the sample.
SAMPLE_SHA256 = {
    "core": "6326bffcd984635da7a8a001930c48c831e413da4834a0ffc8681a4985cf25bc",
    "supplement": "fa4dc3913bf6e7a9bf83f2560a4daf4e7695f2ab5cf61f6db545f1c68f64ee74",
}


def checked_bytes(path: Path, digest: str) -> bytes:
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"corpus digest mismatch: {path}")
    return data


def deep_paragraphs(statutes: list[dict]) -> dict:
    """Require a matching national law, edition date and numbered position."""
    editions = {(s["title_zh"], s["effective_date"]): s for s in statutes}
    manifest = json.loads((ROOT / "corpus/manifest.json").read_text(encoding="utf8"))
    result = {}
    for doc in manifest["corpora"]:
        if doc["norm_level"] != "nationalLaw":
            continue
        title = doc["title_zh"].split("（", 1)[0]
        law = editions.get((title, doc["effective_date"]))
        if not law:
            continue
        path = ROOT / doc["local_file"]
        if path.is_dir():
            for name, digest in doc["files_sha256"].items():
                checked_bytes(path / name, digest)
            articles = parse_china_law_dir(doc["id"], path, ROOT)
            if any(Path(a.source_file).name not in doc["files_sha256"] for a in articles):
                raise ValueError(f"unregistered article in {path}")
        else:
            data = checked_bytes(path, doc["sha256"])
            articles = parse_single_markdown(doc["id"], path, doc["local_file"], source_bytes=data)
        for article in articles:
            for p in article.paragraphs:
                key = law["law_id"], article.article_no, p.para_no
                if key in result:
                    raise ValueError(f"duplicate deep paragraph: {key}")
                result[key] = (p, doc["id"], article.source_file)
    return result


def candidates(mirror: Path):
    index = json.loads(INDEX.read_text(encoding="utf8"))
    statutes = {s["mirror_path"]: s for s in index["statutes"]}
    deep = deep_paragraphs(index["statutes"])
    live = load_live_300_complete(mirror)
    if set(statutes) != {s.mirror_path for s in live}:
        raise ValueError("mirror inventory differs from the pinned skeleton index")
    for record in live:
        law = statutes[record.mirror_path]
        if record.sha256 != law["sha256"]:
            raise ValueError(f"mirror digest mismatch: {record.mirror_path}")
        for a in record.articles.values():
            if not a.article_no:
                continue
            for p in a.paragraphs:
                if p.items or not p.text:
                    continue
                key = law["law_id"], a.article_no, p.para_no
                row = {
                    "law_id": law["law_id"], "article": str(a.article_no).replace("_", "-"),
                    "para": p.para_no, "text": p.text, "title": law["title_zh"],
                    "effective_date": law["effective_date"], "mirror_path": a.source_file,
                    "line": p.line_no, "split": "supplement",
                }
                if key in deep:
                    local, corpus_id, file = deep[key]
                    if local.items or local.text != p.text:
                        continue
                    row.update(split="core", corpus_id=corpus_id, corpus_path=file,
                               corpus_line=local.line_no)
                yield row


def rank(row: dict) -> bytes:
    name = f"element-v1/{row['law_id']}/{row['article']}/{row['para']}"
    return hashlib.sha256(name.encode()).digest()


def sample(rows: list[dict]) -> list[dict]:
    """Sample before annotation. Each core article has equal priority."""
    articles = {}
    for row in sorted(rows, key=rank):
        if row["split"] == "core":
            articles.setdefault((row["law_id"], row["article"]), row)
    # Pick one paragraph per article, then rank articles independently of length.
    ranked = sorted(articles.values(), key=lambda r: rank(dict(r, para=0)))
    reserved = {}
    for row in ranked:
        reserved.setdefault(row["law_id"], row)
    chosen = list(reserved.values()) + [r for r in ranked if reserved[r["law_id"]] is not r]
    if len(chosen) < CORE_SIZE:
        raise ValueError("fewer than 1800 distinct deep-corpus articles")
    core = chosen[:CORE_SIZE]
    extra = []
    used = set(articles)
    by_department = defaultdict(list)
    for row in sorted(rows, key=rank):
        if row["split"] == "supplement" and row["text"].endswith("。"):
            by_department[row["law_id"][:5]].append(row)
    for department in sorted(by_department):
        pool = by_department[department]
        for pattern in (rf"{NUM}元|{NUM}分之|{NUM}倍", r"个月|[一二三四五六七八九十百]+[日年]",
                        r"但是|除外", r"的，", r"."):
            # Three distinct articles per cue. A sparse cue may yield fewer.
            count = 0
            for row in pool:
                key = row["law_id"], row["article"]
                if key not in used and re.search(pattern, row["text"]):
                    extra.append(row)
                    used.add(key)
                    count += 1
                    if count == 3:
                        break
    return core + extra


def check_sample(rows: list[dict]) -> None:
    """Bind the selected paragraphs even when a different real paragraph passes every source check."""
    groups = {split: [] for split in SAMPLE_SHA256}
    for row in rows:
        split = row["split"]
        if split not in groups:
            raise ValueError(f"unknown reference split: {split!r}")
        groups[split].append({k: v for k, v in row.items() if k not in ("fields", "kind_origin")})
    for split, selected in groups.items():
        selected.sort(key=lambda r: (r["law_id"], r["article"], r["para"]))
        data = json.dumps(selected, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        actual = hashlib.sha256(data.encode()).hexdigest()
        if actual != SAMPLE_SHA256[split]:
            raise ValueError(f"sample_drift {split}: {len(selected)} paragraphs, sha256={actual}. "
                             "Reproduce with scripts/element_reference.py --mirror <path> --check")


# The reference contract uses explicit spans in the current paragraph. It does
# not carry over speakers, conditions or time limits from neighbouring text.
DIGITS = "零〇一二三四五六七八九十百千万亿两0-9"
NUM = rf"[{DIGITS}]+"
QUANTITY = rf"(?:{NUM}分之{NUM}|{NUM}元|(?:{NUM}|双)倍|过半数)"
AMOUNT = re.compile(
    rf"(?:(?:不低于|不少于|不得低于|不得少于|不得超过|不超过|未超过|超过|不足|低于|高于|达到)"
    rf"[^。，；{DIGITS}]{{0,28}}?)?"
    rf"{QUANTITY}(?:以上|以下)?(?:(?:至|到)?{QUANTITY}(?:以下|以上)?)?"
)
UNIT = r"(?:个工作日|工作日|个月|小时|日|天|年|分钟)"
DEADLINE = re.compile(
    rf"(?:次年|当年)?{NUM}月{NUM}日(?:前|后|起)?|"
    rf"(?:提前|最长不得超过|最长不超过|最长为|不得超过|不得少于|不能少于|不得低于|不超过|不少于|超过|"
    rf"未满|不满|不足|满|至少|连续|累计)?"
    rf"{NUM}{UNIT}(?:以上|以下|以内|以前|以后|之内|内|前|后|届满|期满以后)?"
    rf"(?:(?:至|到|不足)?{NUM}{UNIT}(?:以下|以上|以内)?)?"
)
TIME_HINT = re.compile(r"时|[年月日天]|期限|届满|期间|期内|期前|期后|到期|立即|当场|届时|之前|之后|事先|事后|提前|尽快|逾期|按期|定期|限期|期满")
KINDS = {
    "duty": r"应当(?!知道|预见|发现|知道的)|必须|有义务|应予|应负|负有[^，。；]*义务",
    "prohibition": r"不得|严禁|禁止|不准|不许",
    "permission": r"(?<!不)可以|得以请求",
    "power": r"(?<!所)(?<!占)(?<!没)(?<!享)有权(?!利(?!用)|益|属|限|威)",
    "right": r"享有|享受[^，。；]*权利",
    "exemption": r"不适用|(?<!拒)不承担[^，。；]*责任|免予|免除|免征|免于|不负[^，。；]*责任|不予处罚",
    "definition": r"是指|本法所称[^。；]*，指|称为",
    "penalty": r"处以|处[有无]期徒刑|[并单判]处|处拘役|处警告|处[^，。；]{0,32}罚款|依法追究刑事责任|给予[^，。；]{0,12}处分",
    "effect": r"无效|不发生效力|不具有[^，。；]*效力|视为|推定|发生法律效力|不生效|具有法律效力",
    "procedure": r"本法自[^，。；]*施行",
    "purpose": r"^为[^。]*制定本法",
}

# Enumerate roles, not associations with a particular article or law. Keep the
# actual wording (including joint subjects) and reject unrecognised modifiers.
ROLES = """
当事人 人民法院 用人单位 公司 债权人 管理人 行政机关 承租人 保管人 任何组织或者个人
买受人 出租人 股东 消费者 承运人 委托人 自然人 经营者 公安机关交通管理部门 债务人
出卖人 受托人 被侵权人 劳动者 权利人 发包人 业主 抵押权人 对方 公司登记机关 民事主体
职工 社会保险经办机构 质权人 承包人 受害人 工会 登记机构 承揽人 物业服务人 董事会
仲裁庭 利害关系人 第三人 借款人 定作人 法律援助机构 用工单位 托运人 寄存人 股东会
该董事 清算组 各级人民政府 司法行政部门 医疗机构 社会保险费征收机构 任何单位和个人
劳务派遣单位 被派遣劳动者 国务院 出质人 占有人 仲裁机构 保证人 行纪人 合伙人 监事会
发起人 代理人 提案人 行为人 有关人员 法律援助人员 受援人 另一方当事人 劳动争议仲裁委员会
申请人 纳税人 建设用地使用权人 留置权人 新债务人 供电人 受益人 受损失的人 债权人会议
有限责任公司 董事 高级管理人员 监事 被授权机关 常务委员会工作机构 国务院法制机构 人民检察院
公安机关 监护人 法人 营利法人的出资人 捐助法人 另一方 医务人员 其医务人员 动物饲养人
任何单位 县级以上人民政府 失业人员 任何组织和个人 夫妻 双方 一方 夫妻双方 父母 子女
非全日制用工双方当事人 有过错的一方 不动产权利人 按份共有人 共有人 其他共有人 土地承包经营权人
地役权人 抵押人 后履行一方 解除权人 用电人 受赠人 贷款人 保理人 旅客 收货人 完成技术成果的个人
存货人 仓单持有人 原物业服务人 继承人 遗嘱人 见证人 遗产管理人 对方当事人 债权人委员会成员
其他股东 认股人 股份有限公司 上市公司 全国人民代表大会 委员长会议 有关国家机关 制定机关
营利法人 社会团体法人 非法人组织 相对人 受欺诈方 受损害方 男方 女方 养父母 生产者 销售者
驾驶人 机动车 非机动车 行人 车辆驾驶人 交通警察 执法人员 律师协会 县级以上人民政府司法行政部门
值班律师 个人 其遗属 有关单位和个人 劳动行政部门 调解组织 直辖市人民政府 鉴定机构 扣缴义务人
税务机关 受侵害的业主 有关当事人 拾得人 用益物权人 土地经营权人 出让人 居住权人 供役地权利人
受让人 担保物权人 其他债权人 恶意占有人 其他连带债务人 任何一方 赠与人 机关法人 次承租人
房屋承租人 应收账款债务人 施工人 多式联运经营人 专利权人 中介人 执行事务合伙人 其他合伙人
受遗赠人 该继承人 连带债权人 债权人委员会 担保权人 债务人的出资人 公司股东 各公司 董事长
公司董事会 发行人 债券受托管理人 起草单位 民政部门 财产代管人 个体工商户 登记机关 清算义务人
捐助人 村民委员会 受胁迫方 被代理人 善意相对人 义务人 信息处理者 任何一方当事人 信用评价人
家庭成员 受胁迫的一方 无过错方 男女双方 非婚生子女 成年子女 外国人 收养人 养子女 送养人
提供劳务一方 患者 侵权人 消费者协会 处罚机关 机动车驾驶人 任何人 当地人民政府 施工作业单位
车辆 乘车人 司法机关 行政机关负责人 银行 财政部门 新闻媒体 妇女 劳动合同当事人 国家 公民
中华人民共和国公民 全国人民代表大会常务委员会 省级人民政府
重复保险的投保人 公安机关交通管理部门及其交通警察 有限责任公司设立时的股东 全国人民代表大会主席团
不动产的相邻权利人 全国人民代表大会及其常务委员会 有关地方人民政府及其部门 机关、企业、学校等单位
技术咨询合同的受托人 凭样品买卖的当事人 共同共有人 国家、集体和私人 专利实施许可合同的许可人
公司债券的登记结算机构 公安机关督察部门 物业服务企业或者其他管理人 企业职工一方与用人单位
劳动争议调解组织的调解员 上市公司控股子公司 全国人民代表大会常务委员会工作机构 国务院劳动行政部门
律师事务所、基层法律服务所 委托开发合同的委托人 地方各级人民政府 技术服务合同的委托人 试用买卖的当事人
外国公司的分支机构 消费者组织 国务院或者省、自治区、直辖市人民政府 技术服务合同的受托人 得利人
网络服务提供者 共同承揽人 技术咨询合同的委托人 主席团常务主席 有关行政部门 要求结婚的男女双方
股份有限公司发起人 以公益为目的的非营利法人 经理 合作开发合同的当事人 农村集体经济组织 村民小组
国家出资公司 宅基地使用权人 疾病预防控制机构 接种单位 城乡集市贸易市场 招收残疾儿童的幼儿园
进出口货物的纳税人 登记管理机关 国务院农业农村主管部门 有关部门 所有权人 土地所有权人 私人
受遗赠人 网络用户 提供劳务一方 外国公司 委托代理人 法定代理人 国家机关 社会团体 事业单位
国有独资公司 股份有限公司的股东 破产人 股东会、董事会或者监事会 省、自治区、直辖市人民政府
国务院司法行政部门 县级以上地方人民政府司法行政部门 县级以上人民政府劳动行政部门 国务院生态环境主管部门
地方各级人民代表大会 人民代表大会常务委员会 全国人民代表大会宪法和法律委员会 司法行政机关
企业 车辆和行人 审计委员会 业主大会 其近亲属 赔偿权利人 被申请人 保险人 继父 继母
""".split()
ROLE = "(?:" + "|".join(sorted(ROLES, key=len, reverse=True)) + ")"
ACTOR = re.compile(
    rf"(?:^|[。；，]|由)(?:但(?:是)?)?(?:承包期内)?({ROLE}(?:(?:、|和|与|或者|及){ROLE})*)"
    r"(?:依法|也|还|均|都|仍|同时|应|有|必须|不得|可以|享有|负有|负责|承担|履行|行使|依照|按照|"
    r"在|因|未|不|违反|，|对|没有|知道|采取|支持|实行|确定|监督|建立|给予|设立|设董事会|"
    r"设独立|保护|根据|加强|提倡|规定|报请|指定|裁决|召集|审理|受理|主持|担任|决定|裁定|"
    r"负担|支付|赔偿|办理|提供|交付|收到|拒绝|拒不|要求|提出|申请|认可|主张|执行|达成|"
    r"取得|协商|处理|处分|聘用|转让|参加|订立|解除|变更|约定|发生|利用|放弃|同意|代表|请求)"
)


def distinct(values) -> list[str]:
    return list(dict.fromkeys(values))


def conditions(text: str) -> list[str] | None:
    """Identify antecedents at the start of an independent clause."""
    found = []
    for clause in re.split("[。；]", text):
        if not clause:
            continue
        # A proviso has its own field. Do not count its trigger twice.
        main = re.split("(?:^|，)但(?:是)?", clause, maxsplit=1)[0]
        if re.fullmatch(r"[^，]*另有(?:规定|约定)的，[^，]+", main):
            continue
        if main.startswith("除") and "外，" in main:
            main = main.split("外，", 1)[1]
        m = re.match(r"(.+?(?:的|时|后|前|情况下|期间))，", main)
        if not m:
            m = re.match(r"((?:如果|若|在|经|因|未经|对于|遇有)[^，]+)，", main)
        if m:
            phrase = m[1]
            if re.search(r"应当|必须|可以|不得|有权|享有|属于|视为|是指|合同是|定义为", phrase):
                return None
            if re.match(r"或者[^，]+的，", main[m.end():]):
                phrase += "，" + main[m.end():].split("，", 1)[0]
            found.append(phrase)
        elif "，" in main and not re.search(r"应当|必须|不得|可以|有权|享有|是指", main.split("，")[0]):
            return None
    if found:
        return distinct(found)
    if re.search(r"如果|必要时|情形|情况下|符合|违反|未经|发生|造成|届满|除外|另有|依照|按照|根据|[前后时在经因]", text):
        return None
    return []


def exceptions(text: str) -> list[str] | None:
    spans = []
    for clause in re.split("[。；]", text):
        if not clause:
            continue
        m = re.search(r"(?:^|，)([^，]*另有(?:规定|约定)的，(?:依照|按照|从|适用)[^，]+)$", clause)
        if m:
            spans.append(m[1])
            clause = clause[:m.start()]
        m = re.search(r"(?:^|，)(但(?:是)?[^。；]+)$", clause)
        if m:
            spans.append(m[1])
            clause = clause[:m.start()]
        m = re.search(r"(?:^|，)(除[^，]+?外)(?:，|$)", clause)
        if m:
            if re.match(r"除(?:应当|遵守|依照|前款规定的)", m[1]) or re.match(r"还|也", clause[m.end():]):
                return None
            spans.append(m[1])
            clause = clause[:m.start()] + clause[m.end():]
        m = re.search(r"(?:^|，)([^，]+除外)$", clause)
        if m:
            spans.append(m[1])
            clause = clause[:m.start()]
        if re.search("除外|另有规定|另有约定|但|除[^，]*外|例外|除非", clause):
            return None
    return distinct(spans)


def time_limits(text: str) -> list[str] | None:
    terms = []
    for clause in re.split("[，。；]", text):
        if re.search(r"[0-9〇零一二三四五六七八九]{4}年", clause):
            return None  # fixed calendar dates are not durations
        for m in DEADLINE.finditer(clause):
            if clause[:m.start()].endswith(("最后", "下一", "自下")):
                return None
            before = clause[:m.start()]
            anchor = re.search(r"(?:自[^，。；]{1,42}?(?:之日|次日|之时|时)起|"
                               r"(?:合同期限届满前|月度或者季度终了后|公司成立大会结束后|"
                               r"知道受遗赠后|标的物交付后|原判刑期以上))$", before)
            terms.append((anchor[0] if anchor else "") + m[0])
    if terms:
        return distinct(terms)
    if TIME_HINT.search(text):
        return None
    return []


def annotate(text: str) -> dict[str, list[str]]:
    fields = {}
    actors = distinct(m[1] for m in ACTOR.finditer(text))
    if actors:
        fields["who"] = actors
    kinds = [kind for kind, pattern in KINDS.items() if re.search(pattern, text)]
    if kinds:
        fields["kind"] = kinds
    for key, classifier in (("cond", conditions), ("exc", exceptions), ("when", time_limits)):
        values = classifier(text)
        if values is not None:
            fields[key] = values
    quantities = distinct(m[0] for m in AMOUNT.finditer(text))
    if quantities or not re.search(r"倍|分之|一半|半数|成数|元|比率|比例|百分|‰|％|%", text):
        fields["amt"] = quantities
    return fields


# Direct AI readings of the source where the general markers did not decide
# the modality. Keys are article.paragraph pairs, never positions in a file.
READINGS = {
    "cn_01_001": {
        "right": "34.1 42.1",
        "duty": "42.1 48.2",
        "procedure": "64.1 98.1",
        "effect": "9.1",
    },
    "cn_02_001": {
        "procedure": "20.1",
    },
    "cn_02_002": {
        "effect": "56.2",
        "procedure": "56.2",
    },
    "cn_02_024": {
        "procedure": "77.1",
    },
    "cn_02_033": {
        "right": "16.1",
    },
    "cn_02_034": {
        "power": "20.1",
    },
    "cn_02_035": {
        "effect": "14.1 53.1 99.1 100.1 102.1",
        "power": "48.1 84.2 87.1 94.1 106.2 114.1 118.1",
        "duty": "54.1 56.2 70.1 71.1 90.1 116.1",
        "procedure": (
            "14.1 22.1 27.1 35.1 47.1 50.1 51.1 52.1 63.1 76.1 78.1 87.1 88.2 93.4 94.1 "
            "96.1 112.2 114.1 118.1"
        ),
        "other": "2.2",
    },
    "cn_02_049": {
        "penalty": "54.1",
    },
    "cn_02_055": {
        "penalty": "63.1",
    },
    "cn_03_001": {
        "other": (
            "2.1 11.1 21.2 68.2 100.2 108.1 116.1 127.1 174.2 205.1 210.2 269.2 283.1 311.3 "
            "319.1 325.1 330.1 343.1 347.3 446.1 458.1 467.2 468.1 508.1 513.1 521.3 602.1 "
            "624.1 644.1 645.1 646.1 647.1 650.1 656.1 684.1 704.1 771.1 795.1 808.1 877.1 "
            "887.1 918.1 960.1 966.1 972.1 984.1 1030.1 1040.1 1072.2 1111.1 1119.1 1176.2"
        ),
        "purpose": "4.1 14.1 206.1 1041.2 1055.1 1126.1",
        "definition": (
            "17.1 20.1 23.1 27.1 70.2 76.2 81.3 87.2 96.1 115.1 389.1 447.2 479.1 495.1 "
            "595.1 648.1 657.1 667.1 681.1 686.1 687.1 691.1 735.1 761.1 809.1 843.1 847.2 "
            "878.2 919.1 951.1 961.1 1034.2 1045.1 1259.1"
        ),
        "effect": (
            "15.1 49.1 51.1 59.1 73.1 77.1 78.1 90.1 119.1 134.2 137.1 138.1 139.1 152.2 "
            "162.1 170.1 172.1 216.1 224.1 228.1 229.1 230.1 242.1 247.1 248.1 249.1 250.1 "
            "251.1 252.1 254.1 274.1 282.1 318.1 320.1 321.1 352.1 383.1 397.1 405.1 413.1 "
            "415.1 429.1 441.1 455.1 457.1 465.2 473.2 483.1 484.1 486.1 487.1 490.1 491.1 "
            "492.2 502.1 504.1 557.2 564.2 567.1 573.1 576.1 600.1 639.1 706.1 717.1 720.1 "
            "734.1 768.1 814.1 885.1 925.1 934.1 939.1 948.1 976.2 996.1 1121.1 1125.2 "
            "1128.1 1129.1 1160.1"
        ),
        "power": "42.2 82.1 163.2 246.2 248.1",
        "exemption": "46.2 589.2 693.1 697.1 698.1 986.1",
        "penalty": (
            "56.2 62.1 104.1 177.1 786.1 842.1 873.2 874.1 1170.1 1171.1 1172.1 1182.1 "
            "1188.2 1197.1 1208.1 1209.1 1210.1 1212.1 1213.1 1214.1 1218.1 1231.1 1241.1 "
            "1242.1 1244.1 1249.1"
        ),
        "procedure": (
            "41.1 78.1 188.1 191.1 194.2 198.1 201.1 203.1 482.1 594.1 692.3 694.2 1078.1 "
            "1087.1 1123.1 1134.1 1139.1"
        ),
        "right": (
            "112.1 113.1 130.1 270.1 328.1 332.2 401.1 416.1 428.1 456.1 1061.1 1062.2 "
            "1070.1 1108.1 1120.1 1228.1"
        ),
        "duty": (
            "413.1 455.1 530.2 534.1 540.1 560.1 573.1 591.2 604.1 606.1 607.1 608.1 640.1 "
            "886.1 952.1 963.2 974.1 1074.2 1075.1 1186.1"
        ),
    },
    "cn_03_005": {
        "other": "213.2",
    },
    "cn_03_006": {
        "right": "2.1",
        "duty": "5.2",
        "purpose": "6.1",
        "penalty": "44.2",
        "other": "62.1",
    },
    "cn_03_007": {
        "right": "3.2",
        "definition": "8.1 62.1 147.1 218.2",
        "purpose": "20.2",
        "procedure": "36.1 61.1 72.1 103.2 201.1 242.1",
        "penalty": "50.1 88.1 192.1 223.1 257.1 262.1",
        "power": "74.2 136.1 215.1 245.2",
        "duty": "82.1 88.1 93.1 120.1 131.2 136.1 138.1 170.1",
        "other": "107.1 110.2 112.1 144.3 176.1",
        "exemption": "152.2",
        "effect": "218.2 247.1",
    },
    "cn_03_011": {
        "other": "9.2",
    },
    "cn_03_013": {
        "duty": "6.1",
    },
    "cn_03_014": {
        "penalty": "36.1",
    },
    "cn_03_020": {
        "procedure": "2.1 4.1 21.1 53.1 54.1 55.1 60.1 62.1 115.3 135.1",
        "effect": "5.1 46.2 64.3 100.1",
        "power": "22.3",
        "other": "25.2",
        "definition": "30.1",
        "exemption": "94.1",
        "penalty": "124.1 125.1 128.1",
    },
    "cn_03_024": {
        "procedure": "27.2",
    },
    "cn_04_010": {
        "power": "55.3",
    },
    "cn_04_020": {
        "duty": "28.1",
    },
    "cn_04_026": {
        "other": "3.1 10.2",
        "power": "17.1 22.1 23.1",
        "procedure": "36.2 72.2 73.1",
        "penalty": "49.1 76.2",
    },
    "cn_04_042": {
        "procedure": "5.1",
    },
    "cn_04_044": {
        "duty": "5.2 35.1 36.1",
        "power": "17.1 41.1 111.1 121.1",
        "other": "25.1 122.1",
        "procedure": "77.1 113.2",
    },
    "cn_05_002": {
        "procedure": "2.2 4.2 12.1 20.1",
        "definition": "9.1",
        "duty": "11.3 12.1 16.1",
        "penalty": "19.1",
        "power": "21.1",
    },
    "cn_05_023": {
        "other": "39.2",
    },
    "cn_06_010": {
        "other": "2.2 14.1 81.1",
        "duty": "5.1 69.1 70.1 88.1",
        "purpose": "6.1 10.3",
        "right": "8.1 12.1 47.1 73.2",
        "power": "9.1 48.1",
        "definition": "16.1 20.1",
        "procedure": "36.1",
        "penalty": "105.1",
    },
    "cn_06_018": {
        "other": "2.2 11.1 96.1",
        "duty": "5.1 16.2 35.2 49.1 76.1",
        "definition": "12.1",
        "effect": "33.1 34.1 97.1",
        "power": "73.1",
        "penalty": "83.1",
    },
    "cn_06_020": {
        "right": "2.1 21.2 40.1",
        "duty": "5.1 6.3 18.1 25.1 41.1 59.1 64.1 65.2 66.1 71.1 95.1",
        "power": "10.3 19.1 24.2 76.1",
        "other": "15.2 26.1 56.2 85.1",
        "effect": "19.1 52.1",
        "definition": "54.2 64.1",
    },
    "cn_06_022": {
        "procedure": "72.1",
    },
    "cn_06_027": {
        "definition": "2.1",
        "purpose": "3.1 18.1",
        "power": "5.1 17.3",
        "other": "11.1 45.2 68.1",
        "procedure": "38.1",
        "duty": "51.1",
    },
    "cn_07_001": {
        "duty": "401.1 881.1",
    },
    "cn_07_006": {
        "power": "62.7",
    },
    "cn_08_001": {
        "purpose": "2.1",
        "other": "6.2 9.1 101.1",
        "effect": "12.2 66.1 67.2 85.1",
        "definition": "15.1 16.1 23.1 24.1 32.1 99.1",
        "duty": "17.5",
        "penalty": "26.3 108.1 149.1 341.3",
        "procedure": "41.1 42.1 51.1 55.1 73.2 80.1 85.1 89.1 246.2",
        "exemption": "88.1 201.4",
    },
    "cn_08_002": {
        "other": "17.1",
    },
    "cn_08_004": {
        "penalty": "3.2",
    },
    "cn_09_001": {
        "power": "19.1",
        "procedure": "211.3",
    },
    "cn_09_002": {
        "procedure": "26.2 99.2",
    },
    "cn_09_007": {
        "duty": "8.1 19.3",
        "procedure": "10.2 25.1 26.1 40.2",
        "power": "18.1 21.1",
        "definition": "22.1",
    },
}


def reviewed_kinds() -> dict[tuple[str, str], list[str]]:
    result = defaultdict(list)
    for law, groups in READINGS.items():
        for kind, locations in groups.items():
            for loc in locations.split():
                result[law, loc].append(kind)
    return dict(result)


def label(rows: list[dict]) -> list[dict]:
    readings = reviewed_kinds()
    reviewed_texts = {}
    for r in rows:
        fields = annotate(r["text"])
        key = r["law_id"], f"{r['article']}.{r['para']}"
        if key in readings:
            fields["kind"] = readings.pop(key)
            reviewed_texts[key] = r["text"]
            r["kind_origin"] = "ai_source_reading"
        else:
            r["kind_origin"] = "rule"
        if not fields.get("kind"):
            raise ValueError(f"modality needs a fresh source reading: {key}")
        r["fields"] = {k: fields[k] for k in FIELDS if k in fields}
    if readings:
        raise ValueError(f"stale source readings: {list(readings)}")
    # Never transfer a direct reading to different wording at the same location.
    reviewed = "\n".join(reviewed_texts[k] for k in sorted(reviewed_texts))
    if hashlib.sha256(reviewed.encode()).hexdigest() != "4b390943666c5132f12ebe47046d0a89f21df838eb5efb50e32187f1487d314d":
        raise ValueError("changed texts need a fresh source reading")
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mirror", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    rows = sample(list(candidates(args.mirror.resolve())))
    check_sample(rows)
    rows = label(rows)
    for split in ("core", "supplement"):
        selected = [r for r in rows if r["split"] == split]
        print(split, len(selected), "scored", dict(Counter(k for r in selected for k in r["fields"])),
              "positive", dict(Counter(k for r in selected for k, v in r["fields"].items() if v)))
    data = "".join(json.dumps(r, ensure_ascii=False, separators=(",", ":")) + "\n" for r in rows).encode()
    if args.check:
        if not SOURCE.exists() or SOURCE.read_bytes() != data:
            print("reference rows differ from the pinned sources", file=sys.stderr)
            return 1
    else:
        SOURCE.parent.mkdir(parents=True, exist_ok=True)
        SOURCE.write_bytes(data)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
