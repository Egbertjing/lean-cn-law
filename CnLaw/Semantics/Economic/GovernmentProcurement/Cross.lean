-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Cross.Timeline
import CnLaw.Semantics.Economic.GovernmentProcurement.Cross.Amounts
import CnLaw.Semantics.Economic.GovernmentProcurement.Cross.Persons

/-! 跨法规系统检测（评分环节以外）。说明见 docs/topics/economic/government-procurement.md。

发现（法条本身的空档或不一致）：
1. 投诉期必然跨过合同签订截止日：`complaint_outlasts_signing`、
   `every_timely_signing_precedes`、`late_complaint_after_lawful_signing`。
2. 暂停签约 / 暂停采购活动与 30 日签约期限没有顺延规定：`holds_exhaust_window`、
   `demo_no_lawful_signing`。
3. 30 日暂停盖不住 30 个工作日的处理期：`decision_not_before`、`pause_cannot_span`、
   `demo_pause_gap`。
4. 单一来源添购 10% 与补充合同 10% 互不计入、审批要求不同：`two_caps_stack`、
   `approval_depends_on_label`。
5. 不回避的后果因席位而异：`representative_exposure`、`same_person_two_seats`。 -/
