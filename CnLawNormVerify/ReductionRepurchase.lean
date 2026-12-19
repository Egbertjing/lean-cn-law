import CnLawNormVerify.Comparison
import CnLaw.Semantics.CivilCommercial.Company.ReductionRepurchase

/-!
公司法（2023-12-29 修订，2024-07-01 施行）普通非同比减资。
官本 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_067c072db6ef4679a2e0180996be4cf8.html
分开核对绑定的完整引文与可识别的抽取字段。只检验列明的票数、时间和证据场景。
未识别的记录不得通过，不由抽取片段断言全文完整或回购请求成立。
-/
namespace CnLaw.Semantics.CompanyLaw.ReductionRepurchase
open LawSource CnLawNormVerify CreditorNotice

private def cite (article : Nat) (path text : String) : SourceText :=
  ⟨⟨.registered "cn_03_007", "2023-12-29", .ordinary article, path⟩, text⟩

private def meeting := cite 116 "3" "股东会作出修改公司章程、增加或者减少注册资本的决议，以及公司合并、分立、解散或者变更公司形式的决议，应当经出席会议的股东所持表决权的三分之二以上通过。"
private def classes := cite 146 "1" "发行类别股的公司，有本法第一百一十六条第三款规定的事项等可能影响类别股股东权利的，除应当依照第一百一十六条第三款的规定经股东会决议外，还应当经出席类别股股东会议的股东所持表决权的三分之二以上通过。"
private def charter := cite 146 "2" "公司章程可以对需经类别股股东会议决议的其他事项作出规定。"
private def purpose := cite 162 "1.1" "（一）减少公司注册资本；"
private def approval := cite 162 "2" "公司因前款第一项、第二项规定的情形收购本公司股份的，应当经股东会决议；公司因前款第三项、第五项、第六项规定的情形收购本公司股份的，可以按照公司章程或者股东会的授权，经三分之二以上董事出席的董事会会议决议。"
private def clocks := cite 224 "2" "公司应当自股东会作出减少注册资本决议之日起十日内通知债权人，并于三十日内在报纸上或者国家企业信用信息公示系统公告。债权人自接到通知之日起三十日内，未接到通知的自公告之日起四十五日内，有权要求公司清偿债务或者提供相应的担保。"
private def proportion := cite 224 "3" "公司减少注册资本，应当按照股东出资或者持有股份的比例相应减少出资额或者股份，法律另有规定、有限责任公司全体股东另有约定或者股份有限公司章程另有规定的除外。"

private def anchored (m : LegalModel α) (primary : SourceText) (also : List SourceText) : Bool :=
  m.reading.source == primary && decide (m.supporting.Perm also)

private def records (s : Snapshot) (t : SourceText) : Option (List Norm) := do
  guard (s.law == "cn_03_007" && s.edition == "2023-12-29")
  let .found ns := lookup t.provision s | none
  return ns

-- 第146条第一款的引句只覆盖后段，另核主体及触发条件。
private def meetingEvidence (s : Snapshot) : Option Unit := do
  let [g] ← records s meeting | none
  let [c] ← records s classes | none
  let [a] ← records s charter | none
  guard (g == ⟨.procedure, "股东会", "作出修改公司章程、增加或者减少注册资本的决议，以及公司合并、分立、解散或者变更公司形式的决议，应当经出席会议的股东所持表决权的三分之二以上通过",
    ["修改公司章程", "增加或者减少注册资本", "公司合并、分立、解散或者变更公司形式"], [], "", "三分之二以上", "", [], meeting.quotation⟩)
  guard (c == ⟨.procedure, "发行类别股的公司", "经股东会决议外，还应当经出席类别股股东会议的股东所持表决权的三分之二以上通过",
    ["有本法第一百一十六条第三款规定的事项等可能影响类别股股东权利"], [], "", "三分之二以上", "", [],
    "除应当依照第一百一十六条第三款的规定经股东会决议外，还应当经出席类别股股东会议的股东所持表决权的三分之二以上通过。"⟩)
  guard (a == ⟨.permission, "公司章程", "规定需经类别股股东会议决议的其他事项", [], [], "", "", "", [], charter.quotation⟩)

-- 第224条第二款只比较公司义务，未核债权人后续行权。
private def clockEvidence (s : Snapshot) : Option Unit := do
  let ns ← records s clocks
  let [d] := ns.filter (·.kind == .duty) | none
  guard (d == ⟨.duty, "公司", "自股东会作出减少注册资本决议之日起十日内通知债权人，并于三十日内在报纸上或者国家企业信用信息公示系统公告",
    ["公司减少注册资本"], [], "自股东会作出减少注册资本决议之日起十日内通知债权人，三十日内公告", "", "", [],
    "公司应当自股东会作出减少注册资本决议之日起十日内通知债权人，并于三十日内在报纸上或者国家企业信用信息公示系统公告。"⟩)

-- 第162条第一款第（一）项在父款例外中按内容核对，非独立项级引证。
-- 第二款只取股东会对应分支，另一分支不作为减资依据。
private def acquisitionEvidence (s : Snapshot) : Option Unit := do
  let [p] ← records s { purpose with provision.paragraph := "1" } | none
  guard (p.kind == .prohibition && p.who == "公司" && p.what == "收购本公司股份" &&
    p.quote == "公司不得收购本公司股份。但是，有下列情形之一的除外" &&
    p.exc.head? == some "减少公司注册资本" && p.exc.count "减少公司注册资本" == 1 &&
    p.cond.isEmpty && p.when.isEmpty && p.amt.isEmpty && p.scope.isEmpty && p.refs.isEmpty)
  let ns ← records s approval
  let [a] := ns.filter (·.cond == ["因前款第一项、第二项规定的情形收购本公司股份"]) | none
  guard (a == ⟨.procedure, "公司", "经股东会决议收购本公司股份",
    ["因前款第一项、第二项规定的情形收购本公司股份"], [], "", "", "", [],
    "公司因前款第一项、第二项规定的情形收购本公司股份的，应当经股东会决议"⟩)
  let [r] ← records s proportion | none
  guard (r == ⟨.duty, "公司", "按照股东出资或者持有股份的比例相应减少出资额或者股份",
    ["公司减少注册资本"], ["法律另有规定", "有限责任公司全体股东另有约定", "股份有限公司章程另有规定"],
    "", "", "", [], proportion.quotation⟩)

private def sample : Evidence :=
  ⟨some true, some true, some true, some true, some true, some true,
   some ⟨120,90,60⟩, some [7], fun _ => some ⟨3,3,2⟩,
   some ⟨10,some 0,some false⟩, some ⟨30,some 0,some false⟩⟩

def votesBindingReview (m : LegalModel (Evidence → Option Bool)) (s : Snapshot) : List Bool :=
  let v := m.expected
  [anchored m meeting [classes, charter], (meetingEvidence s).isSome,
   v sample == some true,
   v {sample with general := some ⟨120,90,59⟩} == some false,
   v {sample with ballot := fun _ => some ⟨3,3,1⟩} == some false,
   v {sample with requiredClasses := some [], ballot := fun _ => some ⟨3,3,1⟩} == some true,
   v {sample with requiredClasses := none} == none,
   v {sample with ballot := fun _ => none} == none]

def timesBindingReview (m : LegalModel (Evidence → Option Timing × Option Timing))
    (s : Snapshot) : List Bool :=
  let t := m.expected
  [anchored m clocks [], (clockEvidence s).isSome,
   t sample == (some .timely, some .timely),
   t {sample with notice := some ⟨11,some 0,some false⟩} == (some .late, some .timely),
   t {sample with publicationEvent := some ⟨31,some 0,some false⟩} == (some .timely, some .late),
   t {sample with notice := none} == (none, some .timely),
   t {sample with notice := some ⟨10,some 0,none⟩} == (some .unresolved, some .timely)]

def documentedBindingReview (m : LegalModel (Evidence → Bool)) (s : Snapshot) : List Bool :=
  let check := m.expected
  [anchored m approval [purpose, proportion, meeting, classes, charter, clocks],
   (meetingEvidence s).isSome, (clockEvidence s).isSome, (acquisitionEvidence s).isSome,
   check sample, !check {sample with acquisitionApprovedByShareholders := none},
   !check {sample with statuteOrCharterException := none},
   !check {sample with ballot := fun _ => some ⟨3,3,1⟩},
   !check {sample with notice := some ⟨11,some 0,some false⟩},
   !check {sample with publicationEvent := none}]

end CnLaw.Semantics.CompanyLaw.ReductionRepurchase
