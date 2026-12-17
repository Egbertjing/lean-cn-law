## 包价旅游合同从订立到求偿

[《中华人民共和国旅游法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_55b4bbc9a30547a9912e7ed61ffa7e20.html) · `cn_05_045` · [2018 年修正版](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf#page=20)，2018-10-26 施行。所用引文与固定镜像一致。

新增模块 `CnLaw.Semantics.Economic.Tourism.ContractPerformance`，命名空间 `CnLaw.Semantics.Tourism.ContractPerformance`。† 标示补登记的既有证明，见 `CnLaw.Semantics.Economic.Tourism.PackageTourContract`，命名空间 `CnLaw.Semantics.PackageTourContract`。

| 条号 | 条件与后果 | 证明 |
| --- | --- | --- |
| 35 | 旅行社以不合理低价组织、诱骗并经购物或另付费项目获不正当利益，才满足第1款。第2款的指定购物、另付费分别核实。协商一致或旅游者要求，还须不影响他人行程。任一款相关违法即可支持请求的违法前提。 | `low_price_iff`、`independent_grounds`、`arrangement_exception_iff`† |
| 35 | 行程结束次日为第1日。无顺延时，第29日及第30日截止前可请求办理退货并先垫货款，或退还项目费。第31日超期。末日时刻未核、结束当日请求均待定。 | `linked_request_window`、`shopping_last_day`† |
| 58 | 书面合同须逐项核对第1至9项，含最低成团人数。第9项按适用规范和约定核定。只缺第9项证据时，其余均满足，书面内容仍待定。旅行社订约时的详细说明只查第2至8项。 | `written_complete_iff`、`explanation_iff` |
| 63 | 因人数不足不能出团时，组团社解除的通知至少提前境内7日、出境30日。6、29日分别不足，7、8和30、31日分别合限。未通知与证据缺失有别。 | `notice_days`、`notice_input_boundary`† |
| 63 | 委托其他旅行社须旅游者书面同意。组团社对旅游者、受托社对组团社负责。仅口头同意欠缺书面形式，明确不同意时旅游者可解除。因人数不足实际解除才按该事由全退已收费用。 | `consent_routes`、`shortfall_full_refund`† |
| 64 | 行程开始前拟转让自身权利义务，旅行社无正当理由不得拒绝。有效转让的增费由旅游者和第三人承担，仅核合计，不推定均分。 | `refusal_bar_iff`†、`allocation_conserves`†、`transfer_missing_evidence`† |
| 69 | 另查接待委托。经同意且地接社有相应资质，核书面委托、权利义务、合同副本和付款。其余满足时，少于成本1分不合，等额或多1分合限。金额缺证待定。同意或资质未确证时不判该组手续。 | `reception_iff`、`reception_floor`、`reception_scope` |
| 70 | 按具体请求核自身原因。自行活动期间未尽提示、救助义务且有相关损害，自身原因排除事由已否定时才肯定相应责任。该事由同时成立或未核时待定。 | `activity_liability_iff`、`competing_causes`、`ordinary_ground_iff`†、`ordinary_pending_iff`† |
| 71 | 地接社或履行辅助人致违约，组团社负责，承担后可追偿。人身或财产损害另查。一般致害原因成立且公共交通及自身原因均排除时，可向致害方或组团社请求，后者承担后可追偿。公共交通经营者致害另列其赔偿和旅行社协助索赔的触发事实。 | `breach_recourse`、`choice_iff`、`injury_routes` |

适用前按第111条核实合同类型和主体。事实相互冲突时输入未定。日期采用从1起的已核公历日序，顺延和截止时刻另核。金额以分计。单凭低价不能认定诱骗。模型不裁断合同效力或迟延通知的法律后果。

第71条中，公共交通经营者的同一行为只计入特别规定。另有独立的地接社或辅助人原因与公共交通或自身原因并存时，选择请求及追偿待定，公共交通的触发事实仍单列。模型不分配责任比例，不推导重复受偿，也不据此认定立法缺陷。
