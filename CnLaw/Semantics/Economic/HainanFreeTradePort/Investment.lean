import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国海南自由贸易港法》投资准入与经营环节的独立条件
2021-06-10 公布施行。https://fgk.chinatax.gov.cn/zcfgk/c100009/c5249174/content.html
第18至20条区分一般开放、外资清单和承诺即入办法。第27、30条分别查零售环节与所得税。
第34条另查境外固废输入。每次核对同一事项，否定只否定所查条件，事实未核用未定。
所得税比例只在配套通知适用范围内比较，金额单位为分。
-/

namespace CnLaw.Semantics.HainanFreeTradePort.Investment
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-- 第18条第2款举例的准入管理领域。 -/
@[legal_model, legal_non_action] inductive Field where
  | security | stability | redLine | publicInterest
  deriving DecidableEq

@[legal_model] def fields : LegalModel (List Field) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 18 "2"
       "涉及国家安全、社会稳定、生态保护红线、重大公共利益等国家实行准入管理的领域除外。"
     methods := [.literal]
     conclusion := "等字前列举四类，另查其他国家实行准入管理的领域。"
     scopeNote := "只列明示例子，不能仅凭行业名称认定受管制。" },
   [.security, .stability, .redLine, .publicInterest]⟩

@[legal_model] def fieldTerms : LegalModel.EnumerationMapping fields :=
  { entries := [("国家安全", [.security]), ("社会稳定", [.stability]),
                ("生态保护红线", [.redLine]), ("重大公共利益", [.publicInterest])] }

/-- 每项输入都查是否属于国家实行准入管理的相应领域，包括未列举领域。 -/
@[legal_model] def opening : LegalModel ((Field → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 18 "2"
       "海南自由贸易港全面放开投资准入，涉及国家安全、社会稳定、生态保护红线、重大公共利益等国家实行准入管理的领域除外。"
     methods := [.literal]
     conclusion := "只有全部排除明列及其他受管理领域，才可肯定适用全面放开规则。"
     scopeNote := "除外仅阻却这一依据，不直接禁止投资。"
     externalFacts := ["逐领域核定事项归属与国家准入管理依据。"] },
   fun managed other => FactStatus.all (other.not :: fields.expected.map (fun f => (managed f).not))⟩

theorem hainan_opening_iff (m : Field → FactStatus) (o : FactStatus) :
    opening.expected m o = .established ↔ o = .negated ∧ ∀ f, m f = .negated := by
  have hn (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  change FactStatus.all _ = .established ↔ _
  simp only [FactStatus.all_eq_established_iff, List.mem_cons, List.mem_map,
    forall_eq_or_imp, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hn]
  simp [fields]
  intro _
  constructor
  · rintro ⟨b,c,d,e⟩ f
    cases f <;> assumption
  · exact fun h => ⟨h _,h _,h _,h _⟩

theorem hainan_redline_blocks (m : Field → FactStatus) (o : FactStatus)
    (h : m .redLine = .established) : opening.expected m o = .negated := by
  simp only [opening, fields, List.map, h, FactStatus.all]
  cases o <;> cases m .security <;> cases m .stability <;> rfl

/-- 第19条，外商投资制度的两个部分须同时落实。 -/
@[legal_model] def foreignRegime : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 19 "1"
       "海南自由贸易港对外商投资实行准入前国民待遇加负面清单管理制度。"
     methods := [.literal]
     conclusion := "加字要求同时核对准入前国民待遇与负面清单管理。"
     scopeNote := "只核制度构成，不决定个案能否投资。"
     externalFacts := ["两部分的落实情况。"] },
   fun treatment listManagement => treatment.and listManagement⟩

theorem hainan_foreign_regime_iff (t l : FactStatus) :
    foreignRegime.expected t l = .established ↔ t = .established ∧ l = .established :=
  FactStatus.and_eq_established_iff t l

@[legal_model] def approver : LegalModel (List OrgId) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 19 "1" "报国务院批准后发布。"
     methods := [.literal]
     conclusion := "批准权属于国务院。"
     scopeNote := "仅指特别适用于港内的外商投资准入负面清单。" }, [stateCouncilOrgId]⟩

@[legal_model] def approvalTerm : LegalModel.EnumerationMapping approver :=
  { entries := [("国务院", [stateCouncilOrgId])] }

@[legal_model, legal_organization_use] def approvalRef : OrganizationReferences approvalTerm :=
  ⟨fun id => some (.organization id)⟩

example : approvalRef.referent stateCouncilOrgId = some (.organization stateCouncilOrgId) := rfl

/-- 对一次已发生的发布，查制定组合和发布前已经报批获准的证据。 -/
@[legal_model] def publication :
    LegalModel (FactStatus → FactStatus → (OrgId → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 19 "1"
       "特别适用于海南自由贸易港的外商投资准入负面清单由国务院有关部门会同海南省制定，报国务院批准后发布。"
     methods := [.literal]
     conclusion := "国务院有关部门制定、海南省共同制定和发布前报经国务院批准缺一不可。"
     scopeNote := "事后批准不满足先后次序。"
     externalFacts := ["同一清单的制定主体和各机关在发布前的批准情况。"] },
   fun departments province prior => (departments.and province).and
     (FactStatus.all (approver.expected.map prior))⟩

theorem hainan_publication_iff (d p : FactStatus) (a : OrgId → FactStatus) :
    publication.expected d p a = .established ↔
      (d = .established ∧ p = .established) ∧ a stateCouncilOrgId = .established := by
  simp [publication, approver, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第20条两款分别查两个文件的制定主体。 -/
@[legal_model] def specialList : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 20 "1"
       "海南自由贸易港放宽市场准入特别清单（特别措施）由国务院有关部门会同海南省制定。"
     methods := [.literal]
     conclusion := "国务院有关部门制定须有海南省共同参与。"
     scopeNote := "只查制定组合，不推断另有或免除批准手续。"
     externalFacts := ["部门制定、海南省会同制定。"] }, fun d p => d.and p⟩

@[legal_model] def commitmentMeasures : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 20 "2"
       "海南自由贸易港实行以过程监管为重点的投资便利措施，逐步实施市场准入承诺即入制。具体办法由海南省会同国务院有关部门制定。"
     methods := [.literal]
     conclusion := "具体办法由海南省制定，国务院有关部门须共同参与。"
     scopeNote := "逐步实施不推出所有市场主体登记只须承诺。"
     externalFacts := ["海南省制定、部门会同制定。"] }, fun p d => p.and d⟩

theorem hainan_joint_instruments (d p province departments : FactStatus) :
    (specialList.expected d p = .established ↔ d = .established ∧ p = .established) ∧
    (commitmentMeasures.expected province departments = .established ↔
      province = .established ∧ departments = .established) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _⟩

theorem hainan_distinct_lists (a : OrgId → FactStatus) (h : a stateCouncilOrgId = .negated) :
    specialList.expected .established .established = .established ∧
    publication.expected .established .established a = .negated := by
  simp only [publication, approver, List.map, FactStatus.all, h]
  exact ⟨rfl,rfl⟩

/-- 同一清单事项，分别核对书面承诺、已交材料合规及全部缺件能否后补。
    无缺件时最后两项都成立。范围未确认或不适用时不判断主管部门义务。 -/
@[legal_model] def onSiteFiling :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := commitmentMeasures.reading.source
     methods := [.systematic]
     conclusion := "适用承诺即入制的事项，书面承诺且已交材料合规、无不可后补的缺件，触发当场备案出证义务。"
     scopeNote := "限第310号令适用的市场主体和事项。未触发不推出拒绝备案，亦不判断登记效力。"
     supporting := [
       ⟨⟨⟨.pending "hainan-order-310" "海南自由贸易港实施市场准入承诺即入制管理规定", "2022-11-30", 2, "3"⟩,
         "海南自由贸易港实施市场准入承诺即入制的事项实行清单管理，依法动态调整，并向社会公布。"⟩,
         .companionNorm, "事项目录及适用范围外核。"⟩,
       ⟨⟨⟨.pending "hainan-order-310" "海南自由贸易港实施市场准入承诺即入制管理规定", "2022-11-30", 7, "1"⟩,
         "对可以在备案后一定期限补交的材料，实行容缺办理、限期补交。"⟩,
         .companionNorm, "仅依法可后补的缺件不阻断当场办理。"⟩,
       ⟨⟨⟨.pending "hainan-order-310" "海南自由贸易港实施市场准入承诺即入制管理规定", "2022-11-30", 8, "1"⟩,
         "市场主体作出书面承诺并提交符合要求的备案材料后，有关主管部门应当当场办理备案手续，出具备案凭证"⟩,
         .companionNorm, "查当场办理及出证义务，不推定已经出证。"⟩]
     externalFacts := ["制度适用、合格书面承诺、已提交部分是否合规、是否无不可后补缺件。"] },
   fun applies written submitted deferrable =>
     if applies = .established then (written.and submitted).and deferrable else .undetermined⟩

theorem hainan_filing_iff (a w s d : FactStatus) :
    onSiteFiling.expected a w s d = .established ↔
      a = .established ∧ (w = .established ∧ s = .established) ∧ d = .established := by
  cases a <;> simp [onSiteFiling, FactStatus.and_eq_established_iff]

theorem hainan_filing_scope (a w s d : FactStatus) (h : a ≠ .established) :
    onSiteFiling.expected a w s d = .undetermined := by simp [onSiteFiling, h]

example : onSiteFiling.expected .established .established .established .negated = .negated := rfl

/-- 第27条第2款只取销售税的零售环节，不推定开征日期。 -/
@[legal_model, legal_non_action] inductive RetailObject where
  | goods | services
  deriving DecidableEq

@[legal_model] def retailObjects : LegalModel (List RetailObject) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 27 "2"
       "在货物和服务零售环节征收销售税"
     methods := [.literal]
     conclusion := "两类对象均受零售环节限定。"
     scopeNote := "不涉及简并的税费清单。" }, [.goods, .services]⟩

@[legal_model] def retailTerms : LegalModel.EnumerationMapping retailObjects :=
  { entries := [("货物", [.goods]), ("服务", [.services])] }

@[legal_model] def salesStage :
    LegalModel (FactStatus → (RetailObject → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 27 "2"
       "在货物和服务零售环节征收销售税"
     methods := [.literal]
     conclusion := "在条文安排的阶段，货物或服务有一类命中且属于零售才符合该环节。"
     scopeNote := "只核制度设计，不能据封关事实计算实际税款。"
     supporting := [⟨.inEdition ⟨"cn_05_062", "2021-06-10"⟩ 27 "2" "全岛封关运作时",
       .relatedProvision, "时间限定取自同款前文。"⟩]
     externalFacts := ["所查是否为封关运作时的制度安排、交易对象、零售属性。"] },
   fun stage covers retail => (stage.and retail).and
     ((retailObjects.expected.map covers).foldr FactStatus.or .negated)⟩

theorem hainan_sales_stage_iff (s r : FactStatus) (f : RetailObject → FactStatus) :
    salesStage.expected s f r = .established ↔
      (s = .established ∧ r = .established) ∧
      (f .goods = .established ∨ f .services = .established) := by
  simp only [salesStage, retailObjects, List.map, List.foldr, FactStatus.and_eq_established_iff]
  apply and_congr_right
  intro _
  cases f .goods <;> cases f .services <;> decide

/-- 第30条的两项一般条件。资格按相应税种核定，不能互相替代。 -/
@[legal_model] def incomeRelief :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 30 "1"
       "对注册在海南自由贸易港符合条件的企业，实行企业所得税优惠；对海南自由贸易港内符合条件的个人，实行个人所得税优惠。"
     methods := [.literal]
     conclusion := "企业看注册地与企业条件，个人看港内范围与个人条件。"
     scopeNote := "分别输出本条两项条件，具体比例另据配套通知。"
     externalFacts := ["企业港内注册、企业资格、个人属港内范围、个人资格。"] },
   fun registered company inside person => (registered.and company, inside.and person)⟩

theorem hainan_income_separation (r c i p : FactStatus) :
    ((incomeRelief.expected r c i p).1 = .established ↔ r = .established ∧ c = .established) ∧
    ((incomeRelief.expected r c i p).2 = .established ↔ i = .established ∧ p = .established) :=
  ⟨FactStatus.and_eq_established_iff _ _, FactStatus.and_eq_established_iff _ _⟩

/-- 限总机构在港内、所得归属已核的企业。金额对为主营业务收入、收入总额。 -/
@[legal_model] def companyRate :
    LegalModel (FactStatus → FactStatus → FactStatus → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 30 "1" "对注册在海南自由贸易港符合条件的企业，实行企业所得税优惠"
     methods := [.systematic]
     conclusion := "本路径查港内注册、实质性运营、目录项目为主营业务及收入占比至少六成，判断能否适用15%税率。"
     scopeNote := "仅查通知第一条港内总机构路径，不处理港外总机构的分支机构。"
     supporting := [
       ⟨⟨⟨.pending "caishui-2020-31" "财政部 税务总局关于海南自由贸易港企业所得税优惠政策的通知", "2020-01-01", 1, "1"⟩,
         "一、对注册在海南自由贸易港并实质性运营的鼓励类产业企业，减按15%的税率征收企业所得税。"⟩,
         .companionNorm, "企业税率与经营条件。"⟩,
       ⟨⟨⟨.pending "caishui-2020-31" "财政部 税务总局关于海南自由贸易港企业所得税优惠政策的通知", "2020-01-01", 1, "2"⟩,
         "本条所称鼓励类产业企业，是指以海南自由贸易港鼓励类产业目录中规定的产业项目为主营业务，且其主营业务收入占企业收入总额60%以上的企业。"⟩,
         .companionNorm, "以上含本数。"⟩,
       ⟨⟨⟨.pending "caishui-2020-31" "财政部 税务总局关于海南自由贸易港企业所得税优惠政策的通知", "2020-01-01", 1, "4"⟩,
         "对总机构设在海南自由贸易港的符合条件的企业，仅就其设在海南自由贸易港的总机构和分支机构的所得，适用15%税率"⟩,
         .companionNorm, "限港内机构所得。"⟩,
       ⟨⟨⟨.pending "caishui-2025-3" "财政部 税务总局关于延续实施海南自由贸易港企业所得税优惠政策的通知", "2025-01-24", 1, "1"⟩,
         "一、《财政部 税务总局关于海南自由贸易港企业所得税优惠政策的通知》（财税〔2020〕31号）规定的税收优惠政策，执行期限延长至2027年12月31日。"⟩,
         .companionNorm, "版本键取落款日，只在延长期内核验。"⟩]
     assumptions := ["金额同一期间同一口径，缺失、总额为零或主营超过总额均待核。"]
     externalFacts := ["注册、实质性运营、目录主营、收入及所得归属。"] },
   fun registered operating listed amounts =>
     match amounts with
     | none => .undetermined
     | some (main,total) =>
       if total = 0 ∨ main > total then .undetermined
       else (incomeRelief.expected registered
         ((operating.and listed).and (.ofBool (decide (60 * total ≤ 100 * main))))
         .undetermined .undetermined).1⟩

theorem hainan_company_rate_iff (r o l : FactStatus) (m t : Nat) :
    companyRate.expected r o l (some (m,t)) = .established ↔
      0 < t ∧ m ≤ t ∧ r = .established ∧ (o = .established ∧ l = .established) ∧ 3*t ≤ 5*m := by
  simp only [companyRate, incomeRelief]
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · simp only [FactStatus.and_eq_established_iff]
    by_cases h : 60*t ≤ 100*m
    · simp [h, FactStatus.ofBool, show 0 < t by omega, show m ≤ t by omega, show 3*t ≤ 5*m by omega]
    · simp [h, FactStatus.ofBool, show ¬ 3*t ≤ 5*m by omega]

/-- 金额有效时，比例不足或任一必要条件明确不成立才判否。其余缺证情形待核。 -/
theorem hainan_company_rate_status (r o l : FactStatus) (m t : Nat) (ht : 0 < t) (hm : m ≤ t) :
    companyRate.expected r o l (some (m,t)) =
      if 5*m < 3*t ∨ r = .negated ∨ o = .negated ∨ l = .negated then .negated
      else if r = .established ∧ o = .established ∧ l = .established then .established
      else .undetermined := by
  simp only [companyRate, incomeRelief, show ¬ (t = 0 ∨ m > t) by omega, ↓reduceIte]
  by_cases h : 5*m < 3*t
  · simp only [h, true_or, ↓reduceIte, show ¬ 60*t ≤ 100*m by omega, decide_false]
    cases r <;> cases o <;> cases l <;> decide
  · simp only [h, false_or, show 60*t ≤ 100*m by omega, decide_true]
    cases r <;> cases o <;> cases l <;> decide

theorem hainan_company_unverified (r o l : FactStatus) (m t : Nat) (h : t = 0 ∨ t < m) :
    companyRate.expected r o l none = .undetermined ∧
    companyRate.expected r o l (some (m,t)) = .undetermined := by
  simp [companyRate, h]

theorem hainan_sixty_percent (k : Nat) (h : 0 < k) :
    let rate := companyRate.expected .established .established .established
    rate (some (3*k-1,5*k)) = .negated ∧ rate (some (3*k,5*k)) = .established ∧
    rate (some (3*k+1,5*k)) = .established := by
  simp only [companyRate, incomeRelief]
  simp [show 5*k ≠ 0 by omega, show ¬ 3*k-1 > 5*k by omega, show ¬ 3*k > 5*k by omega,
    show ¬ 3*k+1 > 5*k by omega, show ¬ 60*(5*k) ≤ 100*(3*k-1) by omega,
    show 60*(5*k) ≤ 100*(3*k) by omega, show 60*(5*k) ≤ 100*(3*k+1) by omega]
  decide

/-- 限通知所涉港内所得。税额和对应计税基础以分计，只查是否存在可免的超额。 -/
@[legal_model] def talentExcess :
    LegalModel (FactStatus → FactStatus → FactStatus → Option (Nat × Nat) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 30 "1" "对海南自由贸易港内符合条件的个人，实行个人所得税优惠。"
     methods := [.systematic]
     conclusion := "港内工作且具备任一类清单资格时，实际税负严格超过15%才有超额可免。"
     scopeNote := "2025至2027年，仅核通知第一项，所得范围与年度汇算另核。不计算减免金额。"
     supporting := [
       ⟨⟨⟨.pending "caishui-2025-4" "关于延续实施海南自由贸易港高端紧缺人才个人所得税政策的通知", "2025-01-01", 1, "1"⟩,
         "一、对在海南自由贸易港工作的高端人才和紧缺人才，其个人所得税实际税负超过15%的部分，予以免征。"⟩,
         .companionNorm, "两类人才分别适用，超过不含本数。"⟩,
       ⟨⟨⟨.pending "caishui-2025-4" "关于延续实施海南自由贸易港高端紧缺人才个人所得税政策的通知", "2025-01-01", 4, "1"⟩,
         "四、对享受上述优惠政策的高端人才和紧缺人才实行清单管理，由海南省商财政部、税务总局制定具体管理办法。"⟩,
         .companionNorm, "两类资格均须按清单核定。"⟩]
     assumptions := ["同一口径的实际税负以税额除以正的计税基础表示。"]
     externalFacts := ["港内工作、高端或紧缺人才各自清单资格、对应税额和计税基础。"] },
   fun working high scarce amounts =>
     match amounts with
     | none => .undetermined
     | some (tax,base) =>
       if base = 0 then .undetermined
       else (incomeRelief.expected .undetermined .undetermined working
         (high.or scarce)).2.and (.ofBool (decide (15 * base < 100 * tax)))⟩

theorem hainan_excess_iff (w h s : FactStatus) (x b : Nat) :
    talentExcess.expected w h s (some (x,b)) = .established ↔
      0 < b ∧ (w = .established ∧ (h = .established ∨ s = .established)) ∧ 3*b < 20*x := by
  have either : h.or s = .established ↔ h = .established ∨ s = .established := by
    cases h <;> cases s <;> decide
  by_cases hb : b = 0
  · simp [talentExcess, hb]
  simp only [talentExcess, hb, ↓reduceIte, incomeRelief, FactStatus.and_eq_established_iff, either]
  by_cases hx : 15*b < 100*x
  · simp [hx, FactStatus.ofBool, show 0 < b by omega, show 3*b < 20*x by omega]
  · simp [hx, FactStatus.ofBool, show ¬ 3*b < 20*x by omega]

/-- 税负超标且港内工作已核时，两类资格均被否定才判否。一类未定、另一类被否定仍待核。 -/
theorem hainan_excess_status (w h s : FactStatus) (x b : Nat) (hb : 0 < b) :
    talentExcess.expected w h s (some (x,b)) =
      if 20*x ≤ 3*b ∨ w = .negated ∨ (h = .negated ∧ s = .negated) then .negated
      else if w = .established ∧ (h = .established ∨ s = .established) then .established
      else .undetermined := by
  simp only [talentExcess, incomeRelief, Nat.ne_of_gt hb, ↓reduceIte]
  by_cases hx : 20*x ≤ 3*b
  · simp only [hx, true_or, ↓reduceIte, show ¬ 15*b < 100*x by omega, decide_false]
    cases w <;> cases h <;> cases s <;> decide
  · simp only [hx, false_or, show 15*b < 100*x by omega, decide_true]
    cases w <;> cases h <;> cases s <;> decide

theorem hainan_excess_unverified (w h s : FactStatus) (x : Nat) :
    talentExcess.expected w h s none = .undetermined ∧
    talentExcess.expected w h s (some (x,0)) = .undetermined := ⟨rfl,rfl⟩

theorem hainan_fifteen_percent (k : Nat) (hk : 0 < k) (h s : FactStatus)
    (eligible : h = .established ∨ s = .established) :
    let relief := talentExcess.expected .established h s
    relief (some (3*k-1,20*k)) = .negated ∧ relief (some (3*k,20*k)) = .negated ∧
    relief (some (3*k+1,20*k)) = .established := by
  have he : h.or s = .established := by cases h <;> cases s <;> simp_all <;> decide
  simp only [talentExcess, incomeRelief, he]
  simp [show 20*k ≠ 0 by omega, show ¬ 15*(20*k) < 100*(3*k-1) by omega,
    show ¬ 15*(20*k) < 100*(3*k) by omega, show 15*(20*k) < 100*(3*k+1) by omega]
  decide

/-- 第34条，针对拟输入物逐项核定来源与固体废物属性。 -/
@[legal_model] def wasteBan : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_062", "2021-06-10"⟩ 34 "1" "禁止境外固体废物输入"
     methods := [.literal]
     conclusion := "境外来源与固体废物属性共同触发输入禁令。"
     scopeNote := "仅限拟输入港内的物品，未命中不推定准入。"
     externalFacts := ["境外来源、固体废物属性。"] }, fun abroad solid => abroad.and solid⟩

theorem hainan_waste_ban_iff (a s : FactStatus) :
    wasteBan.expected a s = .established ↔ a = .established ∧ s = .established :=
  FactStatus.and_eq_established_iff a s

/-- 一般投资开放判断不替代项目所涉具体物品输入审查。 -/
theorem hainan_opening_with_ban (m : Field → FactStatus) (h : ∀ f, m f = .negated) :
    opening.expected m .negated = .established ∧
    wasteBan.expected .established .established = .established :=
  ⟨(hainan_opening_iff _ _).2 ⟨rfl,h⟩,rfl⟩

example : opening.expected (fun _ => .negated) .undetermined = .undetermined := rfl
example : companyRate.expected .established .undetermined .established (some (60,100)) =
    .undetermined := rfl
-- 超过门槛仍缺运营或人才资格证据。改判否定将分别违反两条三态等式。
example : companyRate.expected .established .undetermined .established (some (61,100)) =
    .undetermined := rfl
example : talentExcess.expected .established .undetermined .negated (some (16,100)) =
    .undetermined := rfl
example : talentExcess.expected .established .negated .undetermined (some (16,100)) =
    .undetermined := rfl
example : wasteBan.expected .established .undetermined = .undetermined := rfl

-- 按原文顺序锁定每一主引及其辅引。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [fields.reading, opening.reading, foreignRegime.reading, approver.reading,
     publication.reading, specialList.reading, commitmentMeasures.reading, onSiteFiling.reading, retailObjects.reading,
     salesStage.reading, incomeRelief.reading, companyRate.reading, talentExcess.reading,
     wasteBan.reading].map positions =
      [[(18,"2")], [(18,"2")], [(19,"1")], [(19,"1")], [(19,"1")], [(20,"1")],
       [(20,"2")], [(20,"2"),(2,"3"),(7,"1"),(8,"1")], [(27,"2")], [(27,"2"),(27,"2")], [(30,"1")],
       [(30,"1"),(1,"1"),(1,"2"),(1,"4"),(1,"1")], [(30,"1"),(1,"1"),(4,"1")],
       [(34,"1")]] := rfl

end CnLaw.Semantics.HainanFreeTradePort.Investment
