# 解释变化的影响与结论复用 · 受遗赠双读法

在本目录运行 python -B verify.py（Lean 4.36.0、Python 3.10+，保持断言启用）。脚本核对 upstream.json 的 Git blob，空目录重编，审计 Impact 的 13 条 theorem 与 11 项 def，并逐输入核对原模型、组合判断和 Python 复算。validation.txt 是本次记录。

## 基础和分工

五个 CnLaw 文件取自 maix00 的 [#2242 固定提交](https://github.com/lean-cn-law/lean-cn-law/tree/932fd6441e09f2039d81d733dddd272fa967ee74)，包括完整 Interpretation 与 LegacyAcceptance。本地 v6 的 Fixed、Days、Fields 原样沿用。旧包独立保留。Impact 与 Checks 为本次增量，未改上游。没有编译整份 PR。

## 范围

两种反事实读法 caseDeath、draftNotice，均不据此认定现行法律。死亡日 0，生前已知受遗赠，知悉死亡日 n 从 0 到 76，查询日 q 至少 77。无顺延，截止时刻证据未知。第 76 日接受或放弃，或无声明。意愿取两值。中间状态是查询日窗口和可选声明日窗口的有序对。无声明时第二项不适用。窗口未定是模型明确输出的状态，不是相反的布尔法律结论。程序结果是完整 PartyStep。

## 哪里不同，影响什么

prev_exact、base、next 将两种读法各自的原版 proceduralStep 与同一 judge 对齐。state_diff、delta、absorbed 是全域充要判据，非样本归纳。

| 类别 | 中间状态不同 | 程序结果不同 | 状态不同而结果相同 |
|---|---|---|---|
| 接受 | n ≥ 16 | n ≥ 16 | 无 |
| 放弃 | n ≥ 16 | n = 16 | n > 16 |
| 无声明 | n ≥ q−60 | n ≥ q−60 | 无 |

witness、propagate、unchanged 实际调用 #2242 的 ApplicableDifferenceAt、through、sameJudgmentHere。把事实与查询日分别作为 Facts 和 Instant，两个方向均固定其他输入。比较的是模型返回的明确状态。此处未接入候选注册与自动索引。

## 还能复用什么

transfer_iff 假设原命题已在同一事实域内成立，且性质只依赖给定事实和指定输出。新命题成立当且仅当它在输出改变的输入上仍成立。reuse_C 经 Fields.reconstruction 把复验义务明确写成 C 域的三条条件。拓展输入域、改变命题或读取未纳入输出的中间信息时不能直接套用。

waiver_transfer 用该判据迁移“输出既非参加也非追加为共同原告”。更强的“始终排除”在第 16 天变成待核，waiver_counterexample 给出反例，waiver_reuse 证明排除恰在 n ≠ 16 时成立。第 17 天放弃声明已及时，与旧读法按逾期无声明处理得到相同排除结果。

C 域仅取 q 为 120 或 140。924 个输入中 522 个状态变化，282 个程序输出变化，240 个差异消解。旧读法全部排除，新读法 642 排除、10 待核、136 参加、136 追加。若原命题以放弃为前提，308 个输入中只需复验 4 个变化输入。计数为执行结果，不是实务概率。没有声称自动迁移任意 Lean 证明。
