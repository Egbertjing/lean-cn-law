-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Examples.GovernmentProcurement.Real.Dates
import CnLaw.Semantics.Economic.GovernmentProcurement.Tender
import CnLaw.Semantics.Economic.GovernmentProcurement.Fulfil
import CnLaw.Semantics.Economic.GovernmentProcurement.Route
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Remedy
import CnLaw.Semantics.Economic.GovernmentProcurement.Party

/-!
实体争点的真实案例回放：投标撤回与废标、视为串通、评分规则、低价审查、
供应商资格、中小企业声明、单一来源异议、处理结果。

每条定理只编码处理决定里写明的事实。凡是模型当作外部布尔输入的认定（“是否与
履约无关”“是否实质影响封闭性”之类），定理名里带 `input`，表示这类一致不算
对模型的检验。
-/
namespace RuleGauge.Real

/-! ## 指导性案例24号（J单位新闻策划支持系统，举报案）
4 家投标，3 家通过资格审查，评标委员会已推荐中标候选人；7 月 10 日上午开标评标，
下午 Y 公司申请撤销投标。代理机构以“实质响应不足三家”废标。财政部：开标后不得撤销，
废标无效。 -/

/-- 截止（开标）之后送达的撤回不生效，与撤回的书面形式无关（财政部令第87号第三十四条）。 -/
theorem g24_late_withdrawal (sent closing : Nat) (late : closing ≤ sent)
    (written withdrawal signed stamped sealed : Bool) :
    Tender.changeBid sent closing written withdrawal signed stamped sealed = false := by
  simp [Tender.changeBid, Nat.not_lt.mpr late]

/-- 撤回不生效，三家合格、三家实质响应，模型给出“继续”，不废标；
若把撤回算进去（只剩两家）才会落入不足三家的分支。与财政部一致。 -/
theorem g24_no_cancellation (atThreshold cancelled faulty switch : Bool) :
    Tender.changeBid 1 0 true true true true true = false ∧
    Tender.routeShortage 4 3 3 atThreshold cancelled faulty switch = .proceed ∧
    Tender.shortfall 4 2 2 = true := by
  simp [Tender.changeBid, Tender.routeShortage, Tender.shortfall]

/-! ## 视为串通（财政部令第87号第三十七条） -/

/-- 六种法定情形都不成立时，任何一对投标人都不“视为串通”。 -/
theorem no_listed_ground (l r : Nat) :
    Tender.deemed ⟨l, r, false, false, false, false, false, false, false⟩ = false := by
  simp [Tender.deemed, Tender.grounds]

/-- 指导性案例18号：C、M 公司在采购人供应商库注册邮箱相同、M 公司所列参数与官网
不一致。这两点都不是第三十七条列举的情形（注册邮箱不是“投标文件载明的联系人员”），
模型不认定；财政部：孤立间接证据不能认定恶意串通。一致。 -/
theorem g18_shared_email_not_deemed : Tender.deemed ⟨1, 2, false, false, false, false, false,
    false, false⟩ = false := no_listed_ground 1 2

/-- 指导性案例28号：中标金额接近预算不是法定串通情形；财政部同此意见，且查明
未见投标文件异常一致、相互混装。 -/
theorem g28_price_near_budget_not_deemed : Tender.deemed ⟨1, 2, false, false, false, false,
    false, false, false⟩ = false := no_listed_ground 1 2

/-- 指导性案例13号：四家报价“非常接近”。财政部查阅投标文件未发现串通。是否构成
“报价呈规律性差异”由事实认定输入；按财政部的认定输入为否，模型不认定。 -/
theorem g13_close_prices_input : Tender.deemed ⟨1, 2, false, false, false, false, false,
    false, false⟩ = false := no_listed_ground 1 2

/-- 典型案例9：D 公司投标文件里出现 R 公司的封面页，即“投标文件相互混装”。
模型认定两家都视为串通（投标无效）；财政部认定构成恶意串通并处罚两家。一致。 -/
theorem t9_mixed_files :
    let p : Tender.PairFacts := ⟨1, 2, false, false, false, false, false, true, false⟩
    Tender.deemed p = true ∧ Tender.tainted 1 [p] = true ∧ Tender.tainted 2 [p] = true := by
  decide

/-! ## 评分规则 -/

/-- 指导性案例18号：评分说明规定“7 人以上去掉一个最高分和一个最低分”。只要有这一条，
不论其他评审因素如何设置，模型判评分规则不合规（`trimExtremes`）。财政部：违反规定，
责令改正。一致。 -/
theorem g18_trim_extremes (q d m a i s p : Bool) :
    Tender.factors q d m a i s p true = false := by
  simp [Tender.factors]

/-- 指导性案例22号的价格分条款（“合理低价法”）：低于基准价每 1% 扣 0.6 分，高于每 1%
扣 0.9 分。这里把扣分放大 `基准价/10` 倍以免分数：低于基准时扣 6×(基准−报价)，
高于时扣 9×(报价−基准)。这是为本案临时写的算术说明，不是模型的规则：模型没有
判断某个价格分公式是否属于第五十五条低价优先法的函数，所以该争点记“未覆盖”。 -/
def g22Deduction (bench p : Nat) : Nat :=
  if p ≤ bench then 6 * (bench - p) else 9 * (p - bench)

/-- 在该条款下，基准价以下报价越低扣分越多：低价反而得分低。 -/
theorem g22_lower_scores_worse (bench p q : Nat) (h : p < q) (hq : q ≤ bench) :
    g22Deduction bench q < g22Deduction bench p := by
  simp [g22Deduction, Nat.le_of_lt (Nat.lt_of_lt_of_le h hq), hq]
  omega

/-- 低价优先法的单调性，只是乘法的单调性：同一权重和基准价下，报价低者
`w × b × px ≤ w × b × py`（交叉相乘的形式）。它没有调用评分模块，也不能据此判
该条款是否合第五十五条；与 `g22_lower_scores_worse` 一起只说明两种算法方向相反。
争点 2 记“未覆盖”。 -/
theorem g22_model_prefers_lower (w b px py : Nat) (h : px ≤ py) :
    w * b * px ≤ w * b * py :=
  Nat.mul_le_mul_left _ h

/-- 指导性案例36号与青海省财政厅（2025）同类条款：技术分 45 分，但“△”项 119 个
每项负偏离扣 3 分、“○”项 17 个每项扣 1 分，可扣总分 374 分。分值与量化指标对不上
（`matched`）在模型里是输入；输入为否时模型判评分规则不合规。 -/
theorem qh_unmatched_input (q d a i s p t : Bool) :
    119 * 3 + 17 * 1 = 374 ∧ 45 < 374 ∧ Tender.factors q d false a i s p t = false := by
  simp [Tender.factors]

/-! ## 异常低价审查 -/

/-- 指导性案例19号的招标文件条款：“报价低于其他通过符合性审查投标人平均报价的20%”
即可要求说明。无论读作“低于平均价的 80%”还是“低于平均价的 20%”，都落在模型
（财库〔2026〕2号）平均价标准 50%–65% 的窗口之外。但这不是与官方一致：模型判
不合规的理由是“比例不在窗口内”，而官方的理由是“不得以平均报价为基础”。 -/
def g19Standard (pct : Nat) : Audit.Standards := { budget := 1, limit := 0, meanPct := pct }

theorem g19_outside_window :
    (g19Standard 80).legalWindow = false ∧ (g19Standard 20).legalWindow = false := by
  decide

/-- 模型认可以平均价的 50% 为启动条件，而指导性案例19号的要点是综合评分法
“不得采用以平均报价为基础的方式……启动低价澄清程序”。在本案争点“能否以平均报价
为基础启动”上，模型的答案（可以）与官方相反，判“不一致”；本案数值碰巧在窗口外
只是巧合。另外模型依据的财库〔2026〕2号 2026-02-01 施行，晚于 2017 年的案情。 -/
theorem g19_model_accepts_mean_basis : (g19Standard 50).legalWindow = true := by decide

/-- 福建省财政厅（2025-10-31，彩超分包五）：采购文件规定报价低于最高限价 45% 即启动
审查；投诉称成交价 30 万元/台、预算 100 万元/台（两数都是投诉人的说法，处理决定
没有写成交价、预算和最高限价；这里按投诉人的数字、以预算作上限输入）。不论其他
供应商报价如何，模型判定必须启动审查；启动审查本身双方没有争议。 -/
def fjStandard : Audit.Standards := { budget := 100, limit := 0 }

def fjWinner (review : Nat) : Audit.Submission :=
  { bid := ⟨1, 1, 30, 0, false⟩, review := review }

theorem fj_review_triggered (ps : List Nat) (review : Nat) :
    (Audit.flags fjStandard (Audit.facts fjStandard ps) (fjWinner review)).code ≠ 0 := by
  rw [Audit.trigger_iff]
  right; right; left
  show 100 * 30 < 45 * 100
  decide

/-- 谈判小组审查后认为报价合理（输入 `review = 1`），模型判通过；未作审查结论时模型
只会挂起，不会自动判无效。财政部门：报价合理性审查已依法进行，投诉不成立。起决定
作用的“报价合理”是外部输入，所以只算“一致（输入决定）”。 -/
theorem fj_cleared (ps : List Nat) :
    Audit.classify fjStandard (Audit.facts fjStandard ps) (fjWinner 1) = .cleared ∧
    Audit.classify fjStandard (Audit.facts fjStandard ps) (fjWinner 0) = .pending := by
  have h := fj_review_triggered ps
  constructor
  · exact (Audit.cleared_iff ..).mpr (.inr rfl)
  · exact (Audit.pending_iff ..).mpr ⟨h 0, by decide, by decide⟩

/-! ## 资格条件与差别待遇 -/

/-- 指导性案例25号：资格要求“投标人必须是所投产品的制造商或代理商，代理商投标须提供
制造商的专项授权（如所投产品为进口产品）”，且本项目接受进口产品。厂家授权只对进口
产品要求，模型（财政部令第87号第十七条）不判差别待遇；财政部：投诉事项1不成立。一致。 -/
theorem g25_imported_authorization (scaleQ scaleS : Bool) (hq : scaleQ = false)
    (hs : scaleS = false) : Tender.biased scaleQ scaleS true true = false := by
  simp [Tender.biased, hq, hs]

/-- 指导性案例22号：货物清单每种设备列明三个品牌并要求按所列品牌报价，即“限定或者
指定特定的品牌”。这一认定在模型里是输入；输入后模型判差别待遇。 -/
theorem g22_brand_input (r : Route.Restriction) :
    ({r with designatedPatentBrandOrSupplier := true}).discriminates = true := by
  simp [Route.Restriction.discriminates]

/-- 指导性案例32号：联合体成员 M 公司 2016 年 8 月 11 日被城乡建设局罚款 10 万元。
2022-02-08 以后的口径（财库〔2022〕3号）：“较大数额罚款”为 200 万元以上（行业标准
更高的从其规定），按这一口径不论行业标准填多少，10 万元都不是重大违法记录。本案
审查日在 2019 年，适用的是 `g32_major_before_2022` 的旧口径。 -/
theorem g32_fine_not_major (sector : Nat) : (Route.Penalty.fine 100000 sector).major = false := by
  simp only [Route.Penalty.major, Route.largeFine, decide_eq_false_iff_not]
  omega

/-- 按 2022-02-08 以后的口径：一个除这笔罚款外条件齐全的供应商（文书未指出其他
缺陷），模型判其具备第二十二条的基本条件。这只说明新口径下的结果；本案 2019 年
审查，按旧口径（`g32_major_before_2022`）输入财政部的认定后判不合格，与财政部一致。 -/
def g32Member (sector : Nat) : Route.Supplier :=
  ⟨2, 2, [], false, true, true, true, true, true, true, true, true, none,
    [.fine 100000 sector]⟩

theorem g32_member_eligible (sector today : Nat) : (g32Member sector).basic today = true := by
  have h := g32_fine_not_major sector
  simp [Route.Supplier.basic, g32Member, h]

/-- 罚款日 2016 年 8 月 11 日满三年是 2019 年 8 月 11 日，晚于 2019 年 4 月 4 日招标公告
（日期按 YYYYMMDD 编码），所以罚款在“参加政府采购活动前三年内”；分歧只在金额门槛。 -/
theorem g32_within_three_years : 20190404 < 20160811 + 30000 := by decide

/-- 按日期切换口径（`Party.recordStatus`）：2019 年在财库〔2022〕3号施行前，按处罚领域的
较大数额标准认定。财政部认定 10 万元属建设行政处罚中的较大数额，即该领域标准不高于
10 万元；输入这一认定后模型判不合格，与财政部一致。标准本身是外部输入。 -/
theorem g32_major_before_2022 (sector : Nat) (pos : 0 < sector) (reach : sector ≤ 100000) :
    Party.recordStatus 20190404 [⟨20160811, true, .fine 100000 sector⟩] = some false :=
  Party.pre_opinion_sector_fine _ _ _ _ (by decide) (by decide) pos reach

/-- 对抗检验：不提供领域标准时模型不下结论；同一笔罚款放到 2022 年 2 月 8 日后审查，
按 200 万元门槛判无重大违法记录。 -/
theorem g32_date_switch :
    Party.recordStatus 20190404 [⟨20160811, true, .fine 100000 0⟩] = none ∧
    Party.recordStatus 20220301 [⟨20200811, true, .fine 100000 100000⟩] = some true := by
  decide

/-- 指导性案例41号：办公家具项目把自愿申请的《安全生产标准化证书》设为资格条件。
“与项目特点和合同履行无关”是输入；输入后模型判差别待遇。财政部：投诉事项成立。 -/
theorem g41_unrelated_input (r : Route.Restriction) :
    ({r with unrelated := true}).discriminates = true := Route.unrelated_blocks r

/-- 指导性案例31号：M 公司银行转账交了保证金，但没在电子平台完成“缴纳保证金”确认，
未能参加开标。是否算“未按要求提交保证金”是输入；输入为是，模型判投标无效。
财政部：后果由 M 公司自行承担，驳回投诉。 -/
theorem g31_bond_input (p b : Nat) (cap : Option Nat) (sig inel added other : Bool) :
    Tender.invalid ⟨true, sig, inel, p, b, cap, added, other⟩ = true := by
  simp [Tender.invalid]

/-! ## 中小企业声明（指导性案例35号） -/

/-- 2022 年 6 月 22 日发布招标公告的货物项目，小微企业价格扣除幅度为 6%–10%，招标文件
定 6% 在范围内；C 公司声明为小型企业，主管部门复函为中型企业。模型：中型企业不是
小微企业，声明不真实，不合规。财政部：提供虚假材料谋取中标，中标无效。一致。 -/
theorem g35_medium_not_small :
    Fulfil.benefitRange .goods 20220622 false true false false = .priceDeduction 6 10 ∧
    Fulfil.smallOrMicro .medium = false ∧
    Fulfil.declarationOK true false false = false := by
  decide

/-! ## 评标中发现招标文件违法（指导性案例39号） -/

/-- 评标委员会发现招标文件违反强制性规定而停止评标（`fileBlock`）。不论采购人是否认可
（`fileConfirmed`），模型只给出两种去向：确认后修改文件重新采购，或停止、沟通、记录；
永远不会走到“另组评标委员会继续评审”或“照常核分”。财政部：应修改文件重新组织采购，
另行组建评标委员会违反第六十五条。一致，而且不依赖有争议的“是否确认”。 -/
theorem g39_no_new_panel (x : Tender.ReviewFacts) (h : x.fileBlock = true) :
    Tender.next x ≠ .considerNewPanel ∧ (∀ a, Tender.next x ≠ .checkScores a) ∧
    (x.fileConfirmed = true → Tender.next x = .amendAndRestart) := by
  refine ⟨?_, Tender.hardStop x h, ?_⟩
  · unfold Tender.next
    simp [h]
    split <;> simp
  · intro c
    simp [Tender.next, h, c]

/-- 合同已履行、违法行为影响结果：模型给出“按损失赔偿”路径；财政部认定采购活动违法，
给供应商造成损失的由责任人赔偿。一致。 -/
theorem g39_performed (a : Contest.Alternatives) :
    Contest.supervise { article71or72 := true, remainingImpact := .established }
      .performed a true = some .damagesRoute := by
  simp [Contest.supervise, Contest.Irregularity.triggered, Contest.outcome]

/-! ## 投诉成立后的处理结果（财政部令第94号第三十一条、第三十二条） -/

/-- 指导性案例21号、41号与青海省财政厅（2025）：对采购文件的投诉成立，中标已确定、
未签合同。模型给出“认定中标结果无效、重新开展采购”，与三份决定一致。 -/
theorem documents_named (i : Contest.Impact) (hi : i ≠ .none) (a : Contest.Alternatives)
    (loss : Bool) : Contest.resolve .documents .named i a loss = .invalidateRestart := by
  cases i <;> simp_all [Contest.resolve, Contest.outcome]

/-- 指导性案例22号：采购人已主动暂停、尚未确定中标人。模型给出“重新开展采购”。一致。 -/
theorem g22_before_award (a : Contest.Alternatives) (loss : Bool) :
    Contest.resolve .documents .beforeAward .established a loss = .restart := by
  simp [Contest.resolve, Contest.outcome]

/-- 指导性案例25号：合同已履行。模型：有损失走赔偿，无损失不再处理；财政部：
“给他人造成损失的，相关当事人可依法提起诉讼”。一致。 -/
theorem g25_performed (a : Contest.Alternatives) :
    Contest.resolve .documents .performed .established a true = .damagesRoute ∧
    Contest.resolve .documents .performed .established a false = .performedNoLoss := by
  simp [Contest.resolve, Contest.outcome]

/-- 指导性案例35号：对中标结果的投诉成立、未签合同。模型：合格候选人够数时另行确定，
否则重新采购；财政部的处理结果是同样的二分。一致。 -/
theorem g35_named (a : Contest.Alternatives) :
    Contest.resolve .result .named .established a false =
      (if a.replace then .invalidateReplace else .invalidateRestart) := by
  cases h : a.replace <;> simp [Contest.resolve, Contest.outcome, h]

/-! ## 单一来源公示期内的异议（指导性案例43号，重庆市财政局选送） -/

/-- 公示 10 月 18 日至 24 日（5 个工作日）；10 月 23 日提出异议，10 月 28 日补充论证、
认为异议不成立。公示期满足实施条例第三十八条的 5 个工作日；按模型 `Route.soleObjection`
（异议在公示期满后 5 个工作日内论证，不成立则报财政部门）走异议程序，不进入质疑投诉。
第三项是假设：文书没有写 C 公司是否获取采购文件，这里假设既非参加人也未获取文件，
模型判其对“文件”也无质疑资格。财政部门的理由是异议不属质疑投诉范围，不予受理
投诉。一致的依据是前两项。 -/
theorem g43_objection_route :
    y2019.between (ord 2019 10 17) (ord 2019 10 24) = 5 ∧
    Route.soleObjection 0 (y2019.between (ord 2019 10 24) (ord 2019 10 28)) false =
      .fileWithFinance ∧
    Contest.standing .documents false false = false := by
  decide +kernel

/-! ## 评审结束到公告的时间（指导性案例13号） -/

/-- 8 月 22 日评审结束，8 月 30 日中标公告，相隔 6 个工作日。政府采购法实施条例
第四十三条三段期限（送报告 2 日、确定中标 5 日、公告 2 日）之内存在合法排布，模型
判可以按时；财政部：未违反第四十三条。一致（模型只能判“可能合规”，中间日期文书未载）。 -/
theorem g13_award_timeline :
    y2017.between (ord 2017 8 22) (ord 2017 8 30) = 6 ∧
    Fulfil.ordinaryTimeline (.viaAgency 0 0 0) 4 6 6 = true := by
  decide +kernel

/-- 若代理机构送报告当天采购人即收到，中标公告最晚在评审结束后第 9 个工作日；
送达日不同则没有统一上限（见 `Fulfil.no_end_to_end_limit`）。 -/
theorem g13_upper_bound (r a p n : Nat)
    (ok : Fulfil.ordinaryTimeline (.viaAgency 0 r r) a p n = true) : p ≤ 9 :=
  (Fulfil.same_day_receipt_limit 0 r a p n ok).1

end RuleGauge.Real
