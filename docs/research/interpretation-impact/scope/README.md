# 同一组事实下，否定、例外和出处变动后还能沿用什么？

接续[多解释与差异证明](https://github.com/lean-cn-law/lean-cn-law/discussions/2534)和[语义忠实度实验](https://github.com/lean-cn-law/lean-cn-law/issues/2252)。这是独立的研究回归，固定原件，另外构造错误读法。没有改动法律模型、解释内核或历史回放入口。

## 最小反例

同一条规则的两种写法都可能回答「是」或「否」。如果分别统计两列，容易漏掉下表最后一行。

| 主张进入本问题 A | 规制履行 B | 必然违反 C | 另有规定 D | 按例外层次能继续核对 | 错误平铺能继续核对 |
|---|---|---|---|---|---|
| 1 | 0 | 0 | 0 | 1 | 1 |
| 1 | 1 | 0 | 0 | 0 | 0 |
| 1 | 1 | 1 | 0 | 1 | 0 |

这里只问[合同编通则司法解释第 16 条第 2 款](https://www.court.gov.cn/zixun/xiangqing/419382.html)中的通常不支持路径是否挡住主张。A 为以合同违反强制性规定为由请求认定合同无效，B 为该规定旨在规制订约后的履行行为，C 为履行必然导致违反强制性规定，D 为法律、司法解释另有规定。1 表示相应条件成立。允许继续核对仍然[不能确定最终裁判](Scope.lean#L181)。

- 局部抽象为 `A ∧ ¬(B ∧ ¬(C ∨ D))`，刻意构造的错误读法为 `A ∧ ¬B ∧ ¬(C ∨ D)`。[两式不同恰当且仅当 A 和至少一项例外同时成立](Scope.lean#L161)。
- 允许每个未知字段独立补 0 或 1，前后必须共用同一补全。81 个部分输入中，[33 个始终不变](Scope.lean#L206)，[15 个始终变化](Scope.lean#L225)，33 个要看补全。其中 9 个虽有改变，两边各自的结果集合仍相同。`1**0` 就是一个例子。上表列出其中三种补全，去掉不满足 C 蕴含 B 的组合也能看出差别。
- 同样是两边都无法给唯一答案，`**00` 只能出现 00 和 11，真值可以按事实复用。现实中若条件间另有约束，必须先确定联合可行域，不能直接使用 81 个输入的计数。[空域单列](Scope.lean#L284)。

## 四个有序关键词检查会漏掉的变化

固定材料后，依次插入「并非」或换出处。变化仅发生在内存构造的对照里。弱基线只查预定关键词是否按原顺序出现，完整来源核对原本就能拒绝这些改动。这些例子没有表明上游 [#2242 解释节点与观察](https://github.com/lean-cn-law/lean-cn-law/pull/2242) 或真实法条有缺陷。

| 原件和扰动 | 需要区分的问题 | 核验位置 |
|---|---|---|
| [合同编通则司法解释第 64 条](https://www.court.gov.cn/zixun/xiangqing/419382.html)，在法院回应前插词 | 否定处理或突出主体，不能直接反推支持相反请求。另删除「仅以」作已会被弱基线拦住的对照 | [唯一理由](Scope.lean#L186) |
| [民法典第 1176 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)，在自愿参加前插词 | 只否定自愿与否定整个合取有不同的边界。将参加者免责输出与宽读法比较，风险为假、归因成立、无故意及重大过失时不同 | [合取范围](Scope.lean#L126)与 [attached](verify.py) |
| [指导案例 90 号](https://www.court.gov.cn/fabu/xiangqing/74122.html)，在停车义务前插词 | 无此义务与有相反义务。以全称关系解释义务时，否定能移入全称当且仅当可达域非空且谓词值一致 | [模态条件和反例](Scope.lean#L105) |
| [指导案例 189 号](https://www.court.gov.cn/fabu/xiangqing/382481.html)，文本不动改指 90 号 | 即使真值相同，也不能据此沿用另一来源的签认 | [来源反例](Scope.lean#L280) |

[复算器](verify.py)把判定分为原件一致、来源改变、指定位置存在否定候选和未能解析。仅同一固定条目、相同网址且去空白后逐字相同才沿用文字。插词定位同时保留所有可行位置，无法确认唯一指定位置时停在未定。它不判断真实语法或立法意图，不会自动沿用复核意见。

## 跨版复用的条件

[传递定理](Scope.lean#L87)要求原子含义对应、前后可达情境双向匹配，表达式保留层次。只换同义词可按此验证。例外挪动要另证。[任意深度例外链](Scope.lean#L150)上，外层全部放行、深层未阻断且所改节点翻转时，局部变化才改变最终输出。

[原合同法第 53、114 条](https://www.audit.gov.cn/n7/n34/n58/c109664/content.html)与[民法典第 506、585 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)提供两种检查。对于免责条款，[需要对齐人身伤害与人身损害两个谓词的范围](Scope.lean#L257)限于财产损失分支尚未独立决定该项输出的事实。这里没有假设两词必然同义或异义。对于违约金，分别核请求主体与有权调整主体，保留指导案例 189 号标明的案件适用旧法与所列新条文的区别。没有证明两版法律后果整体等价。

## 离线复验

在仓库根执行，使用 Python 3 和仓库指定的 Lean 4.36.0。无需下载草稿 PR 或整仓构建。

```sh
python3 -B docs/research/interpretation-impact/scope/verify.py
```

[14 段材料](sources.json)取自列明的官方页面，另有[道路交通安全法第 47 条](https://www.samr.gov.cn/zljds/zcfg/art/2023/art_18130867b0fd4e07a3d98c451497ea19.html)等关联片段。按条号或裁判要点、相关法条分段，去页面空白。指导案例只作已见校准。四种已知插入串「不、未、并非、不得」依次试遍 2,086 个码点间隙，8,344 次插入对应 8,327 组观测，17 组各有两种编辑历史。[没有仅凭前后文本总能找回唯一真实位置的函数](Scope.lean#L44)。这不是自然语言准确率。

脚本先核材料摘要及[参加者模型](../../../../CnLaw/Semantics/CivilCommercial/Tort/LiabilityBoundaries.lean#L25-L48)的固定切片，漂移则停止。再将切片、[28 条定理](Scope.lean)和一条连接定理交给 Lean，逐项检查公理依赖，并按 16 个完整输入对照 Python。若复核时升级输入，先独立确认片段、来源与适用范围。脚本没有自动运行于仓库 CI。

## English summary

The replay compares both readings on a shared completion. Nine of 81 partial inputs hide a possible flip behind identical outcome sets. The four controlled edits test scope and source identity. The proofs concern explicit abstractions and a pinned participant model, with no claim of legal equivalence or unseen-case performance.
