import CnLaw.Semantics.Administrative.ResearchCollaboration.ResultRights

/-!
# 《中华人民共和国促进科技成果转化法》定价、奖励和年度报告
2015 年修正，2015-10-01 施行。https://www.most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/201512/t20151204_122621.html

第18、21、43—46条。先核国家设立的研究开发机构、高等院校的特定义务，
再区分完成单位的一般奖励义务和适用法定标准的条件，最后逐笔、逐年度核算。
沿用第2条的职务属性判断。每项事实针对同一单位和相应成果或报告年度，
证据缺失或相互矛盾的事实填未定。各项核验不推断交易效力或个人应得额。
-/

namespace CnLaw.Semantics.TechnologyTransfer.Rewards
open CnLaw CnLaw.Organization CnLaw.Semantics.ResearchCollaboration.ResultRights

/-- 仅在所查主体及事项均已确认属于本规则时给出判断。 -/
@[legal_model] def withinScope (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 第18条明列的价格形成依据。其他方式另核，不以“等”直接认定。 -/
@[legal_model, legal_non_action] inductive PriceBasis where
  | agreement | listing | auction
  deriving DecidableEq

@[legal_model] def prices : LegalModel (List PriceBasis) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 18, "1"⟩,
       "协议定价、在技术交易市场挂牌交易、拍卖等方式"⟩
     methods := [.literal]
     conclusion := "三类均为明示途径，等字保留开放范围。"
     scopeNote := "仅列明示依据，不排除其他合法方式。" },
   [.agreement, .listing, .auction]⟩

@[legal_model] def priceTerms : LegalModel.EnumerationMapping prices :=
  { entries := [("协议定价", [.agreement]), ("在技术交易市场挂牌交易", [.listing]), ("拍卖", [.auction])] }

/-- 先核自主决定依据，再独立核对协议公示。none 表示未定位到明列方式。
第二项只问协议定价是否触发公示，第三项只在触发时核内容。 -/
@[legal_model] structure Pricing where
  autonomy : FactStatus
  noticeDue : FactStatus
  noticeComplete : FactStatus

@[legal_model] def pricing :
    LegalModel (FactStatus → FactStatus → FactStatus → Option PriceBasis →
      FactStatus → FactStatus → Pricing) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 18, "1"⟩,
       "国家设立的研究开发机构、高等院校对其持有的科技成果，可以自主决定转让、许可或者作价投资，但应当通过协议定价、在技术交易市场挂牌交易、拍卖等方式确定价格。通过协议定价的，应当在本单位公示科技成果名称和拟交易价格。"⟩
     methods := [.literal]
     conclusion := "自主决定不免除定价要求。协议定价须同时公示两项，挂牌或拍卖本身不触发该句。"
     scopeNote := "只核第18条的自主决定和公示，不判断其他方式、期限或审批例外。"
     externalFacts := ["国家设立的研发机构或高校、持有、属于转让许可或作价投资、实际定价依据、单位内公示名称及拟交易价格。"]
     assumptions := ["挂牌或拍卖表示仅以该方式定价。确定采用协议定价的按协议分支查。"] },
   fun publicUnit held covered basis name price =>
     let power := withinScope publicUnit (held.and covered)
     let due := withinScope power (match basis with
       | some .agreement => .established
       | some .listing | some .auction => .negated
       | none => .undetermined)
     ⟨power, due, withinScope due (name.and price)⟩⟩

private theorem scope_iff (s r : FactStatus) :
    withinScope s r = .established ↔ s = .established ∧ r = .established := by
  cases s <;> simp [withinScope]

theorem notice_iff (u h c n p : FactStatus) (b : Option PriceBasis) :
    (pricing.expected u h c b n p).noticeComplete = .established ↔
      u = .established ∧ (h = .established ∧ c = .established) ∧
      b = some .agreement ∧ n = .established ∧ p = .established := by
  cases b with
  | none => simp [pricing, scope_iff]
  | some b => cases b <;> simp [pricing, scope_iff, FactStatus.and_eq_established_iff, and_assoc]

theorem pricing_routes (n p : FactStatus) :
    let check := fun b => (pricing.expected .established .established .established b n p).noticeDue
    check (some .agreement) = .established ∧ check (some .listing) = .negated ∧
    check (some .auction) = .negated ∧ check none = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 第21条单位年报的三个说明事项。 -/
@[legal_model, legal_non_action] inductive ReportItem where
  | quantity | conversion | distribution
  deriving DecidableEq

@[legal_model] def items : LegalModel (List ReportItem) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 21, "1"⟩,
       "本单位依法取得的科技成果数量、实施转化情况以及相关收入分配情况"⟩
     methods := [.literal]
     conclusion := "以及连接三项累计要求。"
     scopeNote := "只列本条明示内容。" },
   [.quantity, .conversion, .distribution]⟩

@[legal_model] def itemTerms : LegalModel.EnumerationMapping items :=
  { entries := [("本单位依法取得的科技成果数量", [.quantity]), ("实施转化情况", [.conversion]),
                ("相关收入分配情况", [.distribution])] }

@[legal_model] def report :
    LegalModel (FactStatus → FactStatus → (ReportItem → FactStatus) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 21, "1"⟩,
       "国家设立的研究开发机构、高等院校应当向其主管部门提交科技成果转化情况年度报告，说明本单位依法取得的科技成果数量、实施转化情况以及相关收入分配情况"⟩
     methods := [.literal]
     conclusion := "提交去向和三项说明均须核实。"
     scopeNote := "不判断主管部门后续报送或其他规范的格式要求。"
     externalFacts := ["国家设立的研发机构或高校、向本单位主管部门交年报、各项内容。"] },
   fun u sent content => withinScope u (sent.and (FactStatus.all (items.expected.map content)))⟩

theorem report_iff (u s : FactStatus) (f : ReportItem → FactStatus) :
    report.expected u s f = .established ↔ u = .established ∧ s = .established ∧
      f .quantity = .established ∧ f .conversion = .established ∧ f .distribution = .established := by
  cases u <;> simp [report, withinScope, items, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第46条第2款。另查未依法提交的认定，不从内容瑕疵直接推出。 -/
@[legal_model] def response :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 46, "2"⟩,
       "国家设立的研究开发机构、高等院校未依照本法规定提交科技成果转化情况年度报告的，由其主管部门责令改正；情节严重的，予以通报批评。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨report.reading.source, .relatedProvision, "确定年报主体和提交要求。"⟩]
     conclusion := "主管部门责令改正以未依法提交为条件，通报批评另须严重。"
     scopeNote := "不套用第一款的项目禁限。"
     externalFacts := ["国家设立的研发机构或高校、未依法提交、情节严重。"] },
   fun u failure serious => (withinScope u failure, withinScope u (failure.and serious))⟩

theorem criticism_iff (u f s : FactStatus) :
    (response.expected u f s).2 = .established ↔
      (response.expected u f s).1 = .established ∧ s = .established := by
  cases u <;> simp [response, withinScope, FactStatus.and_eq_established_iff]

theorem correction_only (s : FactStatus) :
    response.expected .established .established s = (.established, s) ∧
    response.expected .negated .established s = (.undetermined, .undetermined) := by
  cases s <;> decide

/-- 第43条对一笔有应付奖励报酬的转化收入，分别核留归和余款使用。 -/
@[legal_model] def proceeds :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 43, "1"⟩,
       "国家设立的研究开发机构、高等院校转化科技成果所获得的收入全部留归本单位，在对完成、转化职务科技成果做出重要贡献的人员给予奖励和报酬后，主要用于科学技术研究开发与成果转化等相关工作。"⟩
     methods := [.literal]
     conclusion := "全部留归与奖励后主要用途分查，后者同时要求先后顺序及用途。"
     scopeNote := "仅查有应付对象且已安排使用的收入，不设主要用途的数值比例。"
     externalFacts := ["国家设立的研发机构或高校、全部留归、使用前已给付应付奖励和报酬、主要用途符合。"] },
   fun u retained prior main => (withinScope u retained, withinScope u (prior.and main))⟩

theorem use_after_payment (r p m : FactStatus) :
    proceeds.expected .established r p m = (.established, .established) ↔
      r = .established ∧ p = .established ∧ m = .established := by
  simp [proceeds, withinScope, FactStatus.and_eq_established_iff]

/-- 第44条第1款。完成单位与所查职务成果须相对应。 -/
@[legal_model] def entitlement :
    LegalModel (ResultFacts → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 44, "1"⟩,
       "职务科技成果转化后，由科技成果完成单位对完成、转化该项科技成果做出重要贡献的人员给予奖励和报酬。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨serviceResult.reading.source, .relatedProvision, "沿用职务成果定义。"⟩]
     conclusion := "转化后核完成或转化中的重要贡献，不以是否订约为条件。"
     scopeNote := "只核本款给付依据，不推定每位参加人均有重要贡献。"
     externalFacts := ["成果事实、完成单位身份、已经转化、对完成和对转化的重要贡献分别核定。"] },
   fun f unit converted creation conversion =>
     withinScope unit ((serviceResult.expected f).and (converted.and (creation.or conversion)))⟩

theorem entitlement_iff (f : ResultFacts) (u c a b : FactStatus) :
    entitlement.expected f u c a b = .established ↔
      u = .established ∧ serviceResult.expected f = .established ∧ c = .established ∧
      (a = .established ∨ b = .established) := by
  simp only [entitlement, scope_iff, FactStatus.and_eq_established_iff]
  cases a <;> cases b <;> simp [FactStatus.or]

/-- 对单位制定规定这一行为查程序，不以另有协议替代程序。 -/
@[legal_model] def ruleProcedure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 44, "2"⟩,
       "科技成果完成单位可以规定或者与科技人员约定奖励和报酬的方式、数额和时限。单位制定相关规定，应当充分听取本单位科技人员的意见，并在本单位公开相关规定。"⟩
     methods := [.literal]
     conclusion := "制定规定时须兼有充分听取意见和单位内公开。"
     scopeNote := "不裁断程序瑕疵是否使规定失效。"
     externalFacts := ["完成单位、制定规定、充分听取本单位科技人员意见、在本单位公开规定。"] },
   fun u adopts heard disclosed => withinScope (u.and adopts) (heard.and disclosed)⟩

theorem procedure_iff (u a h d : FactStatus) :
    ruleProcedure.expected u a h d = .established ↔
      (u = .established ∧ a = .established) ∧ h = .established ∧ d = .established := by
  simp only [ruleProcedure, scope_iff, FactStatus.and_eq_established_iff]

/-- 第45条两条路径共用同一组事实。已确定方式和数额记成立，
两者均未确定记否定，部分确定或效力有争议记未定。仅约定时限不算确定两者。 -/
@[legal_model] def fallback : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 45, "1"⟩,
       "科技成果完成单位未规定、也未与科技人员约定奖励和报酬的方式和数额的，按照下列标准对完成、转化职务科技成果做出重要贡献的人员给予奖励和报酬："⟩
     methods := [.literal]
     conclusion := "两途径均未确定方式和数额才确认适用缺省标准。"
     scopeNote := "只核缺省条件，不决定规定与约定冲突的优先关系。"
     externalFacts := ["本事项的单位规定、与科技人员的约定，部分覆盖或冲突待核。"] },
   fun rule agreement => (rule.or agreement).not⟩

@[legal_model] def floorApplies :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 45, "2"⟩,
       "国家设立的研究开发机构、高等院校规定或者与科技人员约定奖励和报酬的方式和数额应当符合前款第一项至第三项规定的标准。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨fallback.reading.source, .relatedProvision, "未作安排时适用第一款。"⟩,
                    ⟨entitlement.reading.source, .relatedProvision, "先核给付依据。"⟩]
     conclusion := "两途径均空缺或属第二款主体时均须核标准。"
     scopeNote := "第一参数接第44条给付依据。否定仅指两款未强制套用，不能免除给付。"
     externalFacts := ["给付依据、是否国家设立的研发机构或高校、规定与约定覆盖情况。"] },
   fun due publicUnit rule agreement =>
     withinScope due (publicUnit.or (fallback.expected rule agreement))⟩

theorem fallback_iff (r a : FactStatus) :
    fallback.expected r a = .established ↔ r = .negated ∧ a = .negated := by
  cases r <;> cases a <;> decide

theorem mandatory_floor (u r a : FactStatus) :
    floorApplies.expected .established u r a = .established ↔
      u = .established ∨ (r = .negated ∧ a = .negated) := by
  cases u <;> cases r <;> cases a <;> decide

/-- 已有约定时，改变主体即可改变法定标准的约束。 -/
theorem agreed_floor (r : FactStatus) :
    floorApplies.expected .established .established r .established = .established ∧
    floorApplies.expected .established .negated r .established = .negated ∧
    floorApplies.expected .established .undetermined r .established = .undetermined := by
  cases r <;> decide

example : floorApplies.expected .established .negated .undetermined .negated = .undetermined := by decide

/-- 第45条第1款各项的分母。股份和出资比例按该成果形成的份额计算。 -/
@[legal_model, legal_non_action] inductive Basis where
  | transferNet | licenceNet | shares | capital | annualProfit
  deriving DecidableEq

@[legal_model] def income : LegalModel (List Basis) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 45, "1.1"⟩,
       "转让净收入或者许可净收入"⟩
     methods := [.literal]
     conclusion := "转让与许可各取对应净收入，不取交易总价。"
     scopeNote := "限本项列明的计提基数。" },
   [.transferNet, .licenceNet]⟩

@[legal_model] def incomeTerms : LegalModel.EnumerationMapping income :=
  { entries := [("转让净收入", [.transferNet]), ("许可净收入", [.licenceNet])] }

@[legal_model] def equity : LegalModel (List Basis) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 45, "1.2"⟩,
       "股份或者出资比例"⟩
     methods := [.literal]
     conclusion := "按成果形成的股份或出资比例计算，不取企业全部股权。"
     scopeNote := "限本项列明的计提基数。" },
   [.shares, .capital]⟩

@[legal_model] def equityTerms : LegalModel.EnumerationMapping equity :=
  { entries := [("股份", [.shares]), ("出资比例", [.capital])] }

@[legal_model] def profit : LegalModel (List Basis) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 45, "1.3"⟩,
       "营业利润"⟩
     methods := [.literal]
     conclusion := "自行或合作实施按该成果每年的营业利润分别计算。"
     scopeNote := "限本项列明的计提基数。" },
   [.annualProfit]⟩

@[legal_model] def profitTerms : LegalModel.EnumerationMapping profit :=
  { entries := [("营业利润", [.annualProfit])] }

/-- 正基数与实际提取量同单位。金额用分，股份或出资比例以相同分母的整数份计。
负提取或超过所述来源的提取需复核数据；非正基数不推断无须奖励。 -/
@[legal_model] def ratio :
    LegalModel (Basis → Option (Int × Int) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 45, "1.1"⟩,
       "（一）将该项职务科技成果转让、许可给他人实施的，从该项科技成果转让净收入或者许可净收入中提取不低于百分之五十的比例；"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_04_028", "2015-10-01", 45, "1.2"⟩,
         "（二）利用该项职务科技成果作价投资的，从该项科技成果形成的股份或者出资比例中提取不低于百分之五十的比例；"⟩, .relatedProvision, "作价投资同取一半下限。"⟩,
       ⟨⟨⟨.registered "cn_04_028", "2015-10-01", 45, "1.3"⟩,
         "（三）将该项职务科技成果自行实施或者与他人合作实施的，应当在实施转化成功投产后连续三至五年，每年从实施该项科技成果的营业利润中提取不低于百分之五的比例。"⟩, .relatedProvision, "营业利润改按二十分之一逐年核。"⟩]
     conclusion := "不低于含等值，交叉相乘避免舍入。"
     assumptions := ["仅核从该基数中提取的合计，不含其他来源的追加奖励。"]
     scopeNote := "单项比例核验，不决定适用与否、具体年数或个人分配。"
     externalFacts := ["按实际转化方式选定分母，基数和提取量缺任一则缺证。"] },
   fun basis data => match data with
     | none => .undetermined
     | some (base, paid) =>
       if base ≤ 0 ∨ paid < 0 ∨ base < paid then .undetermined
       else if basis = .annualProfit then FactStatus.ofBool (decide (base ≤ 20 * paid))
       else FactStatus.ofBool (decide (base ≤ 2 * paid))⟩

theorem ratio_pending (b : Basis) (x y : Int) :
    ratio.expected b none = .undetermined ∧
    (ratio.expected b (some (x, y)) = .undetermined ↔ x ≤ 0 ∨ y < 0 ∨ x < y) := by
  refine ⟨rfl, ?_⟩
  by_cases h : x ≤ 0 ∨ y < 0 ∨ x < y
  · simp [ratio, h]
  · by_cases a : x ≤ 20 * y <;> by_cases c : x ≤ 2 * y <;>
      cases b <;> simp [ratio, h, a, c, FactStatus.ofBool]

/-- 任意正整倍数，检查下限前一单位、恰好达标和多一单位。 -/
theorem half_edges (b : Basis) (h : b ≠ .annualProfit) (k : Int) (hk : 0 < k) :
    ratio.expected b (some (2*k, k-1)) = .negated ∧
    ratio.expected b (some (2*k, k)) = .established ∧
    ratio.expected b (some (2*k, k+1)) = .established := by
  simp only [ratio, ite_eq_right h, FactStatus.ofBool]
  simp (disch := omega) only [ite_eq_right, decide_eq_false, decide_eq_true, and_self]

theorem profit_edges (k : Int) (hk : 0 < k) :
    ratio.expected .annualProfit (some (20*k, k-1)) = .negated ∧
    ratio.expected .annualProfit (some (20*k, k)) = .established ∧
    ratio.expected .annualProfit (some (20*k, k+1)) = .established := by
  simp only [ratio, ite_true, FactStatus.ofBool]
  simp (disch := omega) only [ite_eq_right, decide_eq_false, decide_eq_true, and_self]

theorem odd_net (k : Nat) :
    ratio.expected .transferNet (some (2*(k : Int)+1, k)) = .negated ∧
    ratio.expected .licenceNet (some (2*(k : Int)+1, (k : Int)+1)) = .established := by
  simp [ratio, FactStatus.ofBool, show ¬ 2*(k : Int)+1 ≤ 2*k by omega,
    show 2*(k : Int)+1 ≤ 2*((k : Int)+1) by omega] <;> omega

/-- 只核所选法定提取期。列表为完整期间，每个年度一项，缺账保留空位。 -/
@[legal_model] def years :
    LegalModel (FactStatus → List (Option (Int × Int)) → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_028", "2015-10-01", 45, "1.3"⟩,
       "（三）将该项职务科技成果自行实施或者与他人合作实施的，应当在实施转化成功投产后连续三至五年，每年从实施该项科技成果的营业利润中提取不低于百分之五的比例。"⟩
     methods := [.literal]
     conclusion := "三至五年含两端，连续性与每年分别满足下限缺一不可。"
     scopeNote := "限自行或合作实施。核候选法定期间，额外给付不据此判违法。"
     externalFacts := ["期间从转化成功投产后连续计算、逐年营业利润和提取额。"]
     assumptions := ["按已核年度列示，不用天数折算，不从不完整台账推定期间长度。"] },
   fun consecutive rows =>
     (FactStatus.ofBool (decide (3 ≤ rows.length ∧ rows.length ≤ 5))).and
       (consecutive.and (FactStatus.all (rows.map (ratio.expected .annualProfit))))⟩

theorem years_iff (c : FactStatus) (xs : List (Option (Int × Int))) :
    years.expected c xs = .established ↔
      (3 ≤ xs.length ∧ xs.length ≤ 5) ∧ c = .established ∧
      ∀ row ∈ xs, ratio.expected .annualProfit row = .established := by
  by_cases h : 3 ≤ xs.length ∧ xs.length ≤ 5 <;>
    simp only [years, h, decide_false, FactStatus.ofBool, FactStatus.and_eq_established_iff,
      FactStatus.all_eq_established_iff] <;> simp

theorem length_edges (row : Option (Int × Int))
    (ok : ratio.expected .annualProfit row = .established) :
    let check := fun n => years.expected .established (List.replicate n row)
    check 2 = .negated ∧ check 3 = .established ∧ check 4 = .established ∧
      check 5 = .established ∧ check 6 = .negated := by
  simp [years, ok]
  decide

/-- 相同利润下，前一年多提一分不能抵后一年少提一分。 -/
theorem no_averaging (k : Int) (hk : 0 < k) :
    let row := fun p => some (20*k, p)
    years.expected .established [row (k+1), row (k-1), row k] = .negated ∧
    years.expected .established [row k, none, row k] = .undetermined ∧
    years.expected .negated [row k, row k, row k] = .negated := by
  obtain ⟨lo, eq, hi⟩ := profit_edges k hk
  have missing := (ratio_pending .annualProfit 0 0).1
  simp only [years, List.map, lo, eq, hi, missing, List.length_cons, List.length_nil]
  exact ⟨rfl, rfl, rfl⟩

example : ratio.expected .shares (some (101, 50)) = .negated ∧
    ratio.expected .capital (some (101, 51)) = .established ∧
    ratio.expected .annualProfit (some (0, 0)) = .undetermined := by decide

/-- 已有约定的国家设立单位，重要贡献仅在转化环节，转让提取仍可能差一分。 -/
theorem agreed_shortfall (f : ResultFacts) (hf : serviceResult.expected f = .established)
    (r : FactStatus) (k : Int) (hk : 0 < k) :
    let due := entitlement.expected f .established .established .negated .established
    floorApplies.expected due .established r .established = .established ∧
    ratio.expected .transferNet (some (2*k, k-1)) = .negated := by
  have hd : entitlement.expected f .established .established .negated .established = .established :=
    (entitlement_iff ..).2 ⟨rfl, hf, rfl, Or.inr rfl⟩
  dsimp only
  rw [hd]
  exact ⟨(agreed_floor r).1, (half_edges .transferNet (by decide) k hk).1⟩

/-- 回归检查分句和所属条号，防止相邻条文错挂。 -/
example :
    [prices.reading.source, pricing.reading.source, items.reading.source, report.reading.source,
     response.reading.source, proceeds.reading.source, entitlement.reading.source,
     ruleProcedure.reading.source, fallback.reading.source, floorApplies.reading.source,
     income.reading.source, equity.reading.source, profit.reading.source, ratio.reading.source,
     years.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(18,"1"), (18,"1"), (21,"1"), (21,"1"), (46,"2"), (43,"1"), (44,"1"), (44,"2"),
     (45,"1"), (45,"2"), (45,"1.1"), (45,"1.2"), (45,"1.3"), (45,"1.1"), (45,"1.3")] := by decide

end CnLaw.Semantics.TechnologyTransfer.Rewards
