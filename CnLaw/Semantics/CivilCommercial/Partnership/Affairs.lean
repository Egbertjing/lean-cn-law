import CnLaw.Kernel.LegalModel.Attributes
-- 组织引用会让本模块提前进入全仓原文核验。按既有发现顺序加载下列两个组织模块，
-- 保持宪法映射记录的排列。二者不提供本法的判断依据。
import CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommission
import CnLaw.Semantics.Constitution.StateInstitutions.HistoricalCentralInstitutions
import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers

/-!
# 《中华人民共和国合伙企业法》普通合伙的协议自治边界
2006-08-27 修订，2007-06-01 施行。第3、16、31至33、37、46条选段。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_28f19c7b1d204e69a131292d0b793078.html

第3条查拟任普通合伙人的资格。其余限普通合伙企业，逐人、逐事项核对。
三值分别表示事实成立、已否定、未核清（含证据冲突）。否定限于所问条件。
-/

namespace CnLaw.Semantics.CivilCommercial.Partnership.Affairs
open CnLaw CnLaw.Organization

@[legal_auxiliary "将三值析取的成立条件展开为命题析取"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 身份可以重叠。事业单位和社会团体的公益性另核。 -/
@[legal_model, legal_non_action] inductive Identity where
  | whollyStateOwned | stateEnterprise | listed | institution | group
  deriving DecidableEq

@[legal_model] def identities : LegalModel (List Identity) :=
  ⟨{ source := ⟨⟨.registered "cn_03_012", "2007-06-01", 3, "1"⟩,
        "国有独资公司、国有企业、上市公司以及公益性的事业单位、社会团体不得成为普通合伙人。"⟩
     methods := [.literal]
     conclusion := "前三类独立受限。公益性至少修饰事业单位，是否兼及社会团体分列。"
     scopeNote := "仅识别普通合伙人禁入类型，不判断有限合伙人资格。" },
   [.whollyStateOwned, .stateEnterprise, .listed, .institution, .group]⟩

@[legal_model] def identityTerms : LegalModel.EnumerationMapping identities :=
  { entries := [("国有独资公司", [.whollyStateOwned]), ("国有企业", [.stateEnterprise]),
      ("上市公司", [.listed]), ("公益性的事业单位", [.institution]), ("社会团体", [.group])] }

@[legal_model, legal_organization_use] def groupRef : OrganizationReferences identityTerms :=
  ⟨fun
    | .group => some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType)
    | _ => none⟩

/-- “公益性的”只修饰紧邻名词，或统摄顿号并列的两个名词。 -/
@[legal_model, legal_non_action] inductive Modifier where
  | nearest | both
  deriving DecidableEq

@[legal_model] def readings : LegalModel (List Modifier) :=
  ⟨{ identities.reading with
     source := identities.reading.source.atPosition 3 "1" "公益性的事业单位、社会团体"
     conclusion := "仅列同一修饰语的两种语法分析，未赋予优先顺序。" },
   [.nearest, .both]⟩

@[legal_model] def modifierTerms : LegalModel.EnumerationMapping readings :=
  { entries := [("公益性的事业单位、社会团体", [.nearest, .both])] }

@[legal_model] def barred :
    LegalModel (Modifier → (Identity → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ identities.reading with
     conclusion := "近接读法下社会团体本身即受限，并列读法下还须公益性。两种分析均不默认采纳。"
     externalFacts := ["同一拟任者的各项身份及公益性质。"] },
   fun reading member publicBenefit =>
     identities.expected.foldr (fun i rest =>
       let qualifier := match i, reading with
         | .institution, _ | .group, .both => publicBenefit
         | _, _ => .established
       ((member i).and qualifier).or rest) .negated⟩

theorem shared_bar_iff (q : Identity → FactStatus) (p : FactStatus) :
    barred.expected .both q p = .established ↔
      q .whollyStateOwned = .established ∨ q .stateEnterprise = .established ∨
      q .listed = .established ∨ (q .institution = .established ∧ p = .established) ∨
      (q .group = .established ∧ p = .established) := by
  simp [barred, identities, either, FactStatus.and_established, FactStatus.and_eq_established_iff]

/-- 合成对照。即便事业单位身份未核，在已否定公益性时也不影响差异。 -/
theorem group_difference (q : Identity → FactStatus)
    (a : q .whollyStateOwned = .negated) (b : q .stateEnterprise = .negated)
    (c : q .listed = .negated) (g : q .group = .established) :
    barred.expected .nearest q .negated = .established ∧
    barred.expected .both q .negated = .negated := by
  cases h : q .institution <;> simp [barred, identities, a, b, c, g, h, FactStatus.and, FactStatus.or]

/-- 对一笔可分辨的出资分别分类。复合出资逐项查，性质未明传 none。 -/
@[legal_model, legal_non_action] inductive Form where
  | money | goods | intellectual | landUse | otherProperty | labor
  deriving DecidableEq

@[legal_model] def forms : LegalModel (List Form) :=
  ⟨{ source := identities.reading.source.atPosition 16 "1"
       "合伙人可以用货币、实物、知识产权、土地使用权或者其他财产权利出资，也可以用劳务出资。"
     methods := [.literal]
     conclusion := "劳务单列，其他财产权利保留开放类别。"
     scopeNote := "仅普通合伙企业。权利性质及能否转移另核。" },
   [.money, .goods, .intellectual, .landUse, .otherProperty, .labor]⟩

@[legal_model] def formTerms : LegalModel.EnumerationMapping forms :=
  { entries := [("货币", [.money]), ("实物", [.goods]), ("知识产权", [.intellectual]),
      ("土地使用权", [.landUse]), ("其他财产权利", [.otherProperty]), ("劳务", [.labor])] }

@[legal_model] def propertyForms : LegalModel (List Form) :=
  ⟨{ source := identities.reading.source.atPosition 16 "2"
       "合伙人以实物、知识产权、土地使用权或者其他财产权利出资"
     methods := [.literal]
     conclusion := "本款估价路径只针对四类财产出资。"
     scopeNote := "不将货币或劳务并入。" },
   [.goods, .intellectual, .landUse, .otherProperty]⟩

@[legal_model] def propertyTerms : LegalModel.EnumerationMapping propertyForms :=
  { entries := [("实物", [.goods]), ("知识产权", [.intellectual]),
      ("土地使用权", [.landUse]), ("其他财产权利", [.otherProperty])] }

/-- 劳务出资的评估办法，两个手续缺一不可。 -/
@[legal_model] def laborMethod : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := identities.reading.source.atPosition 16 "3"
       "合伙人以劳务出资的，其评估办法由全体合伙人协商确定，并在合伙协议中载明。"
     methods := [.literal]
     conclusion := "并列要求全体协商确定和协议载明。"
     scopeNote := "仅查已确定为劳务出资的评估办法，不判价格。"
     externalFacts := ["是否全体协商确定、该办法是否写入协议。"] },
   fun agreed recorded => agreed.and recorded⟩

theorem labor_missing_iff (a r : FactStatus) :
    laborMethod.expected a r = .negated ↔ a = .negated ∨ r = .negated := by
  cases a <;> cases r <;> decide

/-- 第一项查第2款所列估价途径，第二项查第3款评估办法手续。
两项均只报告所问路径的要件是否齐备。 -/
@[legal_model] def valuation :
    LegalModel (Option Form → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := identities.reading.source.atPosition 16 "2"
       "合伙人以实物、知识产权、土地使用权或者其他财产权利出资，需要评估作价的，可以由全体合伙人协商确定，也可以由全体合伙人委托法定评估机构评估。"
     methods := [.literal, .systematic]
     supporting := [⟨forms.reading.source, .relatedProvision, "出资形式。"⟩,
       ⟨laborMethod.reading.source, .relatedProvision, "劳务另查评估办法。"⟩]
     conclusion := "财产需估价时两条途径任选，委托评估不能替代劳务评估办法的全体协商与载明。"
     scopeNote := "不据未走某途径判定出资无效。"
     externalFacts := ["出资形式、是否需要估价、全体是否协商确定（财产查作价，劳务查办法）、是否由全体委托法定机构评估、办法是否载明。"] },
   fun form needed agreed delegated recorded => match form with
     | none => (.undetermined, .undetermined)
     | some .labor => (.negated, laborMethod.expected agreed recorded)
     | some f => ((FactStatus.ofBool (propertyForms.expected.contains f)).and
         (needed.and (agreed.or delegated)), .negated)⟩

theorem property_route_iff (f : Form) (n a d r : FactStatus) :
    (valuation.expected (some f) n a d r).1 = .established ↔
      (f = .goods ∨ f = .intellectual ∨ f = .landUse ∨ f = .otherProperty) ∧
      n = .established ∧ (a = .established ∨ d = .established) := by
  cases f <;> simp [valuation, propertyForms, FactStatus.and_eq_established_iff, either,
    FactStatus.ofBool]

theorem delegation_limit (n r : FactStatus) :
    valuation.expected (some .goods) .established .negated .established r = (.established, .negated) ∧
    valuation.expected (some .labor) n .negated .established r = (.negated, .negated) := by
  exact ⟨rfl, rfl⟩

theorem unknown_form (n a d r : FactStatus) :
    valuation.expected none n a d r = (.undetermined, .undetermined) := by rfl

/-- 第31条的决议事项类别。第2项含两种变更，第4项含两类权利的转让或处分。 -/
@[legal_model, legal_non_action] inductive Matter where
  | name | scopeOrLocation | realEstate | propertyRights | guarantee | outsideManager
  deriving DecidableEq

@[legal_model] def matters : LegalModel (List Matter) :=
  ⟨{ source := identities.reading.source.atPosition 31 "1"
       "除合伙协议另有约定外，合伙企业的下列事项应当经全体合伙人一致同意："
     methods := [.literal]
     supporting := [
       ⟨identities.reading.source.atPosition 31 "1.1" "（一）改变合伙企业的名称；",
         .relatedProvision, "企业名称变更。"⟩,
       ⟨identities.reading.source.atPosition 31 "1.2" "（二）改变合伙企业的经营范围、主要经营场所的地点；",
         .relatedProvision, "经营范围或主要经营场所地点变更。"⟩,
       ⟨identities.reading.source.atPosition 31 "1.3" "（三）处分合伙企业的不动产；",
         .relatedProvision, "限企业不动产。"⟩,
       ⟨identities.reading.source.atPosition 31 "1.4" "（四）转让或者处分合伙企业的知识产权和其他财产权利；",
         .relatedProvision, "包括知识产权以外的其他财产权利。"⟩,
       ⟨identities.reading.source.atPosition 31 "1.5" "（五）以合伙企业名义为他人提供担保；",
         .relatedProvision, "企业名义和为他人担保须兼具。"⟩,
       ⟨identities.reading.source.atPosition 31 "1.6" "（六）聘任合伙人以外的人担任合伙企业的经营管理人员。",
         .relatedProvision, "须为外聘非合伙人担任经营管理人员。"⟩]
     conclusion := "六类事项逐项查明有无另约。"
     scopeNote := "未列事项不据此推断通过方式。" },
   [.name, .scopeOrLocation, .realEstate, .propertyRights, .guarantee, .outsideManager]⟩

@[legal_model] def matterTerms : LegalModel.EnumerationMapping matters :=
  { entries := [("改变合伙企业的名称", [.name]),
      ("改变合伙企业的经营范围、主要经营场所的地点", [.scopeOrLocation]),
      ("处分合伙企业的不动产", [.realEstate]),
      ("转让或者处分合伙企业的知识产权和其他财产权利", [.propertyRights]),
      ("以合伙企业名义为他人提供担保", [.guarantee]),
      ("聘任合伙人以外的人担任合伙企业的经营管理人员", [.outsideManager])] }

/-- 按事项核对。返回第31条默认要求是否适用及是否欠缺该要求的同意。 -/
@[legal_model] def vote :
    LegalModel (Matter → (Matter → FactStatus) → FactStatus → FactStatus × FactStatus) :=
  ⟨{ matters.reading with
     conclusion := "另约只排除所涉事项的法定默认要求，不能证明决议已通过。"
     externalFacts := ["该事项有无适用的另约、全体合伙人是否一致同意。"] },
   fun m exception unanimous =>
     let required := (exception m).not
     (required, required.and unanimous.not)⟩

theorem missing_consent_iff (m : Matter) (e : Matter → FactStatus) (u : FactStatus) :
    (vote.expected m e u).2 = .established ↔ e m = .negated ∧ u = .negated := by
  unfold vote
  cases h : e m <;> cases u <;> simp [h, FactStatus.not, FactStatus.and]

theorem separate_matters (e : Matter → FactStatus) (u : FactStatus)
    (g : e .guarantee = .established) (r : e .realEstate = .negated) :
    vote.expected .guarantee e u = (.negated, .negated) ∧
    vote.expected .realEstate e .negated = (.established, .established) := by
  cases u <;> simp [vote, g, r, FactStatus.not, FactStatus.and]

/-- 同一合伙人的两种竞业方式。 -/
@[legal_model] def competition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := identities.reading.source.atPosition 32 "1"
       "合伙人不得自营或者同他人合作经营与本合伙企业相竞争的业务。"
     methods := [.literal]
     conclusion := "任一方式经营竞争业务即触发本款禁止。"
     scopeNote := "不把下一款的交易例外引入本款。"
     externalFacts := ["自营竞争业务、与他人合作经营竞争业务。"] },
   fun solo joint => solo.or joint⟩

@[legal_model] def selfDeal : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := identities.reading.source.atPosition 32 "2"
       "除合伙协议另有约定或者经全体合伙人一致同意外，合伙人不得同本合伙企业进行交易。"
     methods := [.literal]
     conclusion := "有交易且两项例外均被否定才确认触犯本款。"
     scopeNote := "不推断交易效力或是否损害企业利益。"
     externalFacts := ["与本企业交易、允许该交易的协议约定、全体一致同意。"] },
   fun trade clause consent => trade.and (clause.or consent).not⟩

theorem trade_bar_iff (t a u : FactStatus) :
    selfDeal.expected t a u = .established ↔
      t = .established ∧ a = .negated ∧ u = .negated := by
  cases t <;> cases a <;> cases u <;> decide

theorem competition_despite_consent (s j a : FactStatus) :
    selfDeal.expected .established a .established = .negated ∧
    (competition.expected s j = .established ↔ s = .established ∨ j = .established) := by
  cases a <;> exact ⟨rfl, either s j⟩

example : selfDeal.expected .established .negated .undetermined = .undetermined := by decide

/-- 每次只查利润或亏损中的一项。是否将该项全部归于部分合伙人，须同时核对
总量与受益人或负担人范围。 -/
@[legal_model] def concentration : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := identities.reading.source.atPosition 33 "2"
       "合伙协议不得约定将全部利润分配给部分合伙人或者由部分合伙人承担全部亏损。"
     methods := [.literal]
     conclusion := "全部利润与全部亏损各有独立禁令。只分配其中一部分不能单凭该部分认定触禁。"
     scopeNote := "对同一约定的完整安排核对，不从单次付款推断约定。"
     externalFacts := ["所核群体是否取得全部利润或承担全部亏损、是否只占全体合伙人的一部分。"] },
   fun entire properSubset => entire.and properSubset⟩

/-- 适用依据或审查状态。 -/
@[legal_model, legal_non_action] inductive Basis where
  | agreement | prohibited | negotiation | paidRatio | equal | pending
  deriving DecidableEq

attribute [legal_auxiliary "证据不足时计算暂停的状态，不属于法定分配方式"] Basis.pending

/-- 第一项为有无明确约定。只有确定有明确约定时才查其内容（全部、部分人）。
确定没有明确约定包括未约定和约定不明确。 -/
@[legal_model] def allocation :
    LegalModel (FactStatus → FactStatus × FactStatus → FactStatus → FactStatus → Basis) :=
  ⟨{ source := identities.reading.source.atPosition 33 "1"
       "合伙企业的利润分配、亏损分担，按照合伙协议的约定办理；合伙协议未约定或者约定不明确的，由合伙人协商决定；协商不成的，由合伙人按照实缴出资比例分配、分担；无法确定出资比例的，由合伙人平均分配、分担。"
     methods := [.literal, .systematic]
     supporting := [⟨concentration.reading.source, .relatedProvision, "先查明确条款是否触犯本条禁令。"⟩]
     conclusion := "明确条款触禁时标出禁止，不径行改成平均。缺约或不明才转协商，协商不成才查实缴比例。"
     scopeNote := "利润与亏损分别调用。只选依据，不算金额，不判条款效力及替代方案。"
     externalFacts := ["所查条款、协商是否成功、实缴比例是否可以确定。否定须确证失败或不能确定。"] },
   fun clear content negotiated ascertainable => match clear with
     | .undetermined => .pending
     | .established => match concentration.expected content.1 content.2 with
       | .established => .prohibited
       | .negated => .agreement
       | .undetermined => .pending
     | .negated => match negotiated with
       | .established => .negotiation
       | .undetermined => .pending
       | .negated => match ascertainable with
         | .established => .paidRatio
         | .negated => .equal
         | .undetermined => .pending⟩

@[legal_model] def bases : LegalModel (List Basis) :=
  ⟨{ allocation.reading with
     source := identities.reading.source.atPosition 33 "1"
       "按照合伙协议的约定办理；合伙协议未约定或者约定不明确的，由合伙人协商决定；协商不成的，由合伙人按照实缴出资比例分配、分担；无法确定出资比例的，由合伙人平均分配、分担。"
     supporting := []
     conclusion := "按适用顺序列出四种依据。" },
   [.agreement, .negotiation, .paidRatio, .equal]⟩

@[legal_model] def basisTerms : LegalModel.EnumerationMapping bases :=
  { entries := [("按照合伙协议的约定办理", [.agreement]),
      ("合伙协议未约定或者约定不明确的，由合伙人协商决定", [.negotiation]),
      ("协商不成的，由合伙人按照实缴出资比例分配、分担", [.paidRatio]),
      ("无法确定出资比例的，由合伙人平均分配、分担", [.equal])] }

@[legal_model] def barResult : LegalModel (List Basis) :=
  ⟨{ concentration.reading with
     source := identities.reading.source.atPosition 33 "2" "合伙协议不得约定"
     conclusion := "禁止约定的效果单列，具体对象见本款完整判断。" }, [.prohibited]⟩

@[legal_model] def barTerm : LegalModel.EnumerationMapping barResult :=
  { entries := [("合伙协议不得约定", [.prohibited])] }

theorem prohibited_iff (a p n r : FactStatus) :
    allocation.expected .established (a, p) n r = .prohibited ↔
      a = .established ∧ p = .established := by
  cases a <;> cases p <;> simp [allocation, concentration, FactStatus.and]

theorem equal_last_iff (c : FactStatus) (v : FactStatus × FactStatus) (n r : FactStatus) :
    allocation.expected c v n r = .equal ↔
      c = .negated ∧ n = .negated ∧ r = .negated := by
  cases c with
  | established => obtain ⟨a, p⟩ := v; cases a <;> cases p <;> simp [allocation, concentration, FactStatus.and]
  | undetermined => simp [allocation]
  | negated => cases n <;> cases r <;> simp [allocation]

theorem fallback_order (v : FactStatus × FactStatus) (r : FactStatus) :
    allocation.expected .negated v .established r = .negotiation ∧
    allocation.expected .negated v .undetermined r = .pending ∧
    (allocation.expected .negated v .negated r = .paidRatio ↔ r = .established) := by
  cases r <;> simp [allocation]

theorem independent_terms (n r : FactStatus) :
    allocation.expected .established (.established, .negated) n r = .agreement ∧
    allocation.expected .established (.established, .established) n r = .prohibited ∧
    allocation.expected .undetermined (.established, .established) n r = .pending := by
  exact ⟨rfl, rfl, rfl⟩

/-- 所查交易中，企业对执行权或代表权的限制能否据本条被阻却。 -/
@[legal_model] def shield : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := identities.reading.source.atPosition 37 "1"
       "合伙企业对合伙人执行合伙事务以及对外代表合伙企业权利的限制，不得对抗善意第三人。"
     methods := [.literal]
     conclusion := "善意第三人面对任一种相关限制均受本条保护。"
     scopeNote := "仅查不得对抗的依据，未满足不反推能够对抗。"
     externalFacts := ["适用于该行为的执行权限制、代表权限制、第三人善意。"] },
   fun execution representation goodFaith => (execution.or representation).and goodFaith⟩

theorem shield_iff (x y g : FactStatus) :
    shield.expected x y g = .established ↔
      (x = .established ∨ y = .established) ∧ g = .established := by
  rw [shield, FactStatus.and_eq_established_iff, either]

/-- 担保事项的内部同意欠缺与外部善意保护可并存。代表权限制须独立取证。 -/
theorem internal_and_external (e : Matter → FactStatus) (x : FactStatus)
    (h : e .guarantee = .negated) :
    (vote.expected .guarantee e .negated).2 = .established ∧
    shield.expected x .established .established = .established := by
  exact ⟨(missing_consent_iff _ _ _).2 ⟨h, rfl⟩, (shield_iff _ _ _).2 ⟨Or.inr rfl, rfl⟩⟩

/-- 返回第46条退伙条件与通知要求的独立核对结果。 -/
@[legal_model] def withdrawal :
    LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus × FactStatus) :=
  ⟨{ source := identities.reading.source.atPosition 46 "1"
       "合伙协议未约定合伙期限的，合伙人在不给合伙企业事务执行造成不利影响的情况下，可以退伙，但应当提前三十日通知其他合伙人。"
     methods := [.literal]
     conclusion := "未约定期限且不造成不利影响时可依本条退伙。提前三十日为最低提前量，另列通知核对结果。"
     scopeNote := "第二项只查通知事实是否达标，不判退伙生效或赔偿。"
     assumptions := ["取已通知者中依法核定的最短提前日数，未核清日数用 none，同日为零。漏通知至少一人属未全通知。"]
     externalFacts := ["有无约定期限、有无不利影响、通知覆盖及提前日数。"] },
   fun fixedTerm adverse complete days =>
     (fixedTerm.not.and adverse.not, complete.and (match days with
       | none => .undetermined
       | some d => .ofBool (decide (30 ≤ d))))⟩

theorem withdrawal_iff (f a c : FactStatus) (d : Nat) :
    withdrawal.expected f a c (some d) = (.established, .established) ↔
      (f = .negated ∧ a = .negated) ∧ c = .established ∧ 30 ≤ d := by
  by_cases h : 30 ≤ d <;> cases f <;> cases a <;>
    simp [withdrawal, h, FactStatus.ofBool, FactStatus.not, FactStatus.and_eq_established_iff]

theorem notice_evidence (f a : FactStatus) (d : Option Nat) :
    (withdrawal.expected f a .negated d).2 = .negated ∧
    (withdrawal.expected f a .established none).2 = .undetermined ∧
    (withdrawal.expected f a .undetermined none).2 = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

theorem notice_edges (f a : FactStatus) :
    (withdrawal.expected f a .established (some 0)).2 = .negated ∧
    (withdrawal.expected f a .established (some 29)).2 = .negated ∧
    (withdrawal.expected f a .established (some 30)).2 = .established ∧
    (withdrawal.expected f a .established (some 31)).2 = .established ∧
    (withdrawal.expected f a .undetermined (some 31)).2 = .undetermined := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- 规则值相同也不能容许条号、款项或组织引用错位。
example : groupRef.referent .group =
    some (.organizationType CnLaw.Semantics.Constitution.IndependentPowers.socialGroupType) := by rfl

example : [identities.provision, readings.provision, forms.provision, propertyForms.provision,
    laborMethod.provision, valuation.provision, matters.provision, competition.provision,
    selfDeal.provision, concentration.provision, allocation.provision, bases.provision,
    barResult.provision, shield.provision, withdrawal.provision].map
      (fun p => (p.article, p.paragraph)) =
    [(3, "1"), (3, "1"), (16, "1"), (16, "2"), (16, "3"), (16, "2"), (31, "1"),
     (32, "1"), (32, "2"), (33, "2"), (33, "1"), (33, "1"), (33, "2"), (37, "1"),
     (46, "1")] := by rfl

example : matters.supporting.map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(31, "1.1"), (31, "1.2"), (31, "1.3"), (31, "1.4"), (31, "1.5"), (31, "1.6")] := by rfl

end CnLaw.Semantics.CivilCommercial.Partnership.Affairs
