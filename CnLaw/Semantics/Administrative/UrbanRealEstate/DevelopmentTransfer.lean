import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国城市房地产管理法》开发迟延、转让限制与抵押处分
2019-08-26 第三次修正，2020-01-01 施行。第26、38至41、51、52、62条选段。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/zfjcs/art/2023/art_4f2801aad61c4e44b2d65ac46811b29f.html
按同一宗地、同一交易核查。金额为分，年限用已经核定的完整公历月数表示。
各条只输出指定条件或义务，未核定的适用范围不推定为免责。
-/

namespace CnLaw.Semantics.Administrative.UrbanRealEstate.DevelopmentTransfer
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值否定的真值表，供例外及禁止条件证明复用"]
private theorem not_yes (a : FactStatus) : a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取成立的真值表"]
private theorem either_yes (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第26条。每项输入均须核实与迟延的因果关系。 -/

@[legal_model, legal_non_action] inductive Cause where
  | forceMajeure | government | department | preparation
  deriving DecidableEq

@[legal_model] def causes : LegalModel (List Cause) :=
  ⟨{ source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 26 "1"
        "但是，因不可抗力或者政府、政府有关部门的行为或者动工开发必需的前期工作造成动工开发迟延的除外。"
     methods := [.literal]
     conclusion := "政府及其有关部门分列取证，任一法定原因造成迟延即适用但书。"
     scopeNote := "仅有前期工作尚不足，须为动工所必需且造成迟延。" },
   [.forceMajeure, .government, .department, .preparation]⟩

@[legal_model] def causeTerms : LegalModel.EnumerationMapping causes where
  entries := [("不可抗力", [.forceMajeure]), ("政府、政府有关部门的行为", [.government, .department]),
    ("动工开发必需的前期工作", [.preparation])]

/-- 两项分别为收费、无偿收回的时间及例外条件。满二年不据此判断能否并用。 -/
@[legal_model] def idle (grantedDevelopment unstarted : FactStatus)
    (months : Option Nat) (cause : Cause → FactStatus) : FactStatus × FactStatus :=
  if grantedDevelopment = .established then
    let clear := FactStatus.all (causes.expected.map fun c => (cause c).not)
    let test (limit : Nat) := unstarted.and (clear.and (match months with
      | none => .undetermined
      | some m => FactStatus.ofBool (decide (limit ≤ m))))
    (test 12, test 24)
  else (.undetermined, .undetermined)

@[legal_model] def idleRule := LegalModel.mk
  { source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 26 "1"
        "以出让方式取得土地使用权进行房地产开发的，必须按照土地使用权出让合同约定的土地用途、动工开发期限开发土地。超过出让合同约定的动工开发日期满一年未动工开发的，可以征收相当于土地使用权出让金百分之二十以下的土地闲置费；满二年未动工开发的，可以无偿收回土地使用权；但是，因不可抗力或者政府、政府有关部门的行为或者动工开发必需的前期工作造成动工开发迟延的除外。"
    methods := [.literal]
    conclusion := "满含本数，但书同时限制两项权限。分别查时间下限，不推定已作决定。"
    scopeNote := "仅出让取得并进行房地产开发。未动工按核查时点判断，不追溯已动工项目的历史责任。"
    assumptions := ["一年按十二个完整公历月。尚未超过约定日记零。"]
    externalFacts := ["合同动工日后已满月数及起算、顺延由外部核定，未核定输入空值。"] }
  idle

@[legal_model] def withinCap : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 26 "1"
        "超过出让合同约定的动工开发日期满一年未动工开发的，可以征收相当于土地使用权出让金百分之二十以下的土地闲置费"
     methods := [.literal]
     conclusion := "以下含本数，拟征额的五倍不超过出让金即未超上限。"
     scopeNote := "只查上界，不选定实征费率。两额均为已核定的整数分。" },
   fun premium fee => decide (5 * fee ≤ premium)⟩

theorem idle_thresholds (m : Nat) (u : FactStatus) (c : Cause → FactStatus) :
    let clear := u = .established ∧ c .forceMajeure = .negated ∧ c .government = .negated ∧
      c .department = .negated ∧ c .preparation = .negated
    ((idle .established u (some m) c).1 = .established ↔ clear ∧ 12 ≤ m) ∧
    ((idle .established u (some m) c).2 = .established ↔ clear ∧ 24 ≤ m) := by
  simp [idle, causes, FactStatus.all, FactStatus.and_eq_established_iff, not_yes,
    show ∀ b, FactStatus.ofBool b = .established ↔ b = true by intro b; cases b <;> decide,
    and_assoc]

theorem delay_exception (m : Option Nat) (u : FactStatus) (c : Cause → FactStatus)
    (x : Cause) (h : c x = .established) :
    idle .established u m c = (.negated, .negated) := by
  have left (a : FactStatus) : FactStatus.and .negated a = .negated := by cases a <;> rfl
  have right (a : FactStatus) : a.and .negated = .negated := by cases a <;> rfl
  cases x <;> simp [idle, causes, FactStatus.all, h, left, right,
    show FactStatus.not .established = .negated from rfl]

theorem idle_missing (c : Cause → FactStatus) (h : ∀ x, c x = .negated) :
    idle .established .established none c = (.undetermined, .undetermined) := by
  simp [idle, causes, h]
  <;> rfl

theorem cap_edges (k : Nat) :
    withinCap.expected (5 * k) k = true ∧
    withinCap.expected (5 * k) (k + 1) = false ∧
    withinCap.expected (5 * k) (k - 1) = true ∧
    ∀ p f, withinCap.expected p f = true ↔ f ≤ p / 5 := by
  simp [withinCap]
  constructor <;> intros <;> omega

/-- 即使时间与原因已有证据，也须先确定出让开发范围。 -/
theorem idle_uncertain (scope u : FactStatus) (m : Option Nat) (c : Cause → FactStatus)
    (hs : scope ≠ .established) :
    idle scope u m c = (.undetermined, .undetermined) := by
  simp [idle, hs]

example :
    let check m := idle .established .established (some m) (fun _ => .negated)
    check 11 = (.negated, .negated) ∧ check 12 = (.established, .negated) ∧
    check 13 = check 12 ∧ check 23 = check 12 ∧ check 24 = (.established, .established) ∧
    check 25 = check 24 := by decide

/-! ## 第39条与第38条第1、3项。先核条件，再核禁止事由。 -/

@[legal_model] def landPapers : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 39 "1.1"
        "（一）按照出让合同约定已经支付全部土地使用权出让金，并取得土地使用权证书；"
     methods := [.literal]
     conclusion := "依约付清与取得土地使用权证书须同时满足。"
     scopeNote := "限出让土地转让，付款本身不能证明领证。" },
   FactStatus.and⟩

@[legal_model, legal_non_action] inductive Project where
  | housing | tract
  deriving DecidableEq

@[legal_model] def projects : LegalModel (List Project) :=
  ⟨{ source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 39 "1.2"
        "（二）按照出让合同约定进行投资开发，属于房屋建设工程的，完成开发投资总额的百分之二十五以上，属于成片开发土地的，形成工业用地或者其他建设用地条件。"
     methods := [.literal]
     conclusion := "依约投资开发为共同要求。各项目条件随所属类型分别检查。"
     scopeNote := "不预设两类互斥。混合项目须先核定各标准适用范围及金额口径。" },
   [.housing, .tract]⟩

@[legal_model] def projectTerms : LegalModel.EnumerationMapping projects where
  entries := [("房屋建设工程", [.housing]), ("成片开发土地", [.tract])]

/-- 金额依次为已完成开发投资、开发投资总额。总额为零时不作比例判断。 -/
@[legal_model] def quarter : Option (Nat × Nat) → FactStatus
  | none | some (_, 0) => .undetermined
  | some (paid, n + 1) => if 4 * paid ≥ n + 1 then .established else .negated

@[legal_model] structure Development where
  asAgreed : FactStatus
  belongs : Project → FactStatus
  investment : Option (Nat × Nat)
  industrialReady : FactStatus
  otherConstructionReady : FactStatus

@[legal_model] def progress (d : Development) : FactStatus :=
  d.asAgreed.and (FactStatus.all (projects.expected.map fun p =>
    (d.belongs p).not.or (match p with
      | .housing => quarter d.investment
      | .tract => d.industrialReady.or d.otherConstructionReady)))

@[legal_model] def progressRule := LegalModel.mk
  { projects.reading with
    assumptions := ["以上含本数。以分交叉相乘，缺证或分母为零保留未定。"]
    externalFacts := ["依约开发、各类型适用事实、相应投资与用地条件。"] }
  progress

@[legal_model] def builtPaper : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 39 "2"
        "转让房地产时房屋已经建成的，还应当持有房屋所有权证书。"
     methods := [.literal]
     conclusion := "仅在转让时房屋已建成的情形追加房屋所有权证书要求。"
     scopeNote := "判断附加条件，不推定其他条件齐备。" },
   fun built paper => built.not.or paper⟩

@[legal_model] structure Transfer where
  paidInFull : FactStatus
  landCertificate : FactStatus
  development : Development
  built : FactStatus
  houseCertificate : FactStatus

@[legal_model] def conditions (f : Transfer) : FactStatus :=
  (landPapers.expected f.paidInFull f.landCertificate).and
    ((progress f.development).and (builtPaper.expected f.built f.houseCertificate))

@[legal_model] def transferRule := LegalModel.mk
  { source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 39 "1"
        "以出让方式取得土地使用权的，转让房地产时，应当符合下列条件："
    supporting := [⟨landPapers.reading.source, .relatedProvision, "支付和领证。"⟩,
      ⟨projects.reading.source, .relatedProvision, "开发程度。"⟩,
      ⟨builtPaper.reading.source, .relatedProvision, "建成时追加持证。"⟩]
    methods := [.literal, .systematic]
    conclusion := "两项累积，建成时再查房屋证书。"
    scopeNote := "只计算出让路径的条件，适用性另核。" }
  conditions

/-- 第1项和第3项各自的禁止事由。第3项查已依法收回，不能代入收回权限。 -/
@[legal_model] def bars (granted recovered : FactStatus) (f : Transfer) : FactStatus × FactStatus :=
  (if granted = .established then (conditions f).not else .undetermined, recovered)

@[legal_model] def barRule := LegalModel.mk
  { source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 38 "1"
        "下列房地产，不得转让："
    supporting := [⟨.inEdition ⟨"cn_04_021", "2020-01-01"⟩ 38 "1.1"
        "（一）以出让方式取得土地使用权的，不符合本法第三十九条规定的条件的；", .relatedProvision, "转致第39条。"⟩,
      ⟨.inEdition ⟨"cn_04_021", "2020-01-01"⟩ 38 "1.3"
        "（三）依法收回土地使用权的；", .relatedProvision, "收回须已发生。"⟩,
      ⟨transferRule.reading.source, .relatedProvision, "出让条件。"⟩]
    methods := [.literal, .systematic]
    conclusion := "出让转让条件已否定或已依法收回各自足以禁止转让。"
    scopeNote := "分项输出，其他项未查。第1项范围不明或不符时该项未决，不判断合同效力。" }
  bars

theorem investment_edges (k : Nat) :
    let total := 4 * (k + 1)
    quarter (some (k, total)) = .negated ∧
    quarter (some (k + 1, total)) = .established ∧
    quarter (some (k + 2, total)) = .established ∧
    quarter (some (k, 0)) = .undetermined ∧ quarter none = .undetermined := by
  dsimp
  simp [quarter, Nat.mul_add]
  <;> omega

theorem investment_exact (p n : Nat) :
    quarter (some (p, n + 1)) = .established ↔ n + 1 ≤ 4 * p := by
  simp [quarter, ge_iff_le]

theorem transfer_iff (f : Transfer) :
    let d := f.development
    conditions f = .established ↔
      f.paidInFull = .established ∧ f.landCertificate = .established ∧
      d.asAgreed = .established ∧
      (d.belongs .housing = .negated ∨ quarter d.investment = .established) ∧
      (d.belongs .tract = .negated ∨ d.industrialReady = .established ∨
        d.otherConstructionReady = .established) ∧
      (f.built = .negated ∨ f.houseCertificate = .established) := by
  simp [conditions, landPapers, progress, projects, builtPaper, FactStatus.all,
    FactStatus.and_eq_established_iff, either_yes, not_yes, and_assoc]

/-- 即使投资正好达标，若另属成片开发且两种条件都未形成，仍触发第1项。 -/
theorem tract_bar (k : Nat) (r : FactStatus) :
    bars .established r
      ⟨.established, .established,
       ⟨.established, fun _ => .established, some (k + 1, 4 * (k + 1)), .negated, .negated⟩,
       .negated, .undetermined⟩ = (.established, r) := by
  unfold bars conditions progress
  simp only [projects, List.map, (investment_edges k).2.1]
  rfl

-- 纯成片开发不要求提供房建投资额；仅其他建设用地条件形成也可满足。
example :
    let project : Development :=
      ⟨.established, (fun | .housing => .negated | .tract => .established),
       none, .negated, .established⟩
    let f : Transfer := ⟨.established, .established, project, .established, .undetermined⟩
    conditions f = .undetermined ∧
    conditions { f with houseCertificate := .established } = .established ∧
    (bars .established .negated { f with houseCertificate := .negated }).1 = .established := by
  decide

theorem recovery_distinct (m : Nat) (hm : 24 ≤ m) (f : Transfer) (r : FactStatus) :
    (idle .established .established (some m) (fun _ => .negated)).2 = .established ∧
    (bars .established r f).2 = r ∧
    ((bars .established r f).1 = .established ↔ conditions f = .negated) := by
  exact ⟨(idle_thresholds m _ _).2.mpr ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hm⟩, rfl, not_yes _⟩

/-! ## 第40、41条。核对划拨转让的责任主体和合同形式。 -/

/-- 依次为报批义务、受让方办理出让并缴金义务、转让方处理土地收益义务。
准予与免办两项均指有批准权政府的有效决定，不用申请代替决定。 -/
@[legal_model] def allocation (allocatedTransfer approved waiver : FactStatus) :
    FactStatus × FactStatus × FactStatus :=
  if allocatedTransfer = .established then
    if approved = .negated ∧ waiver = .established then
      (.established, .undetermined, .undetermined)
    else (.established, approved.and waiver.not, waiver)
  else (.undetermined, .undetermined, .undetermined)

@[legal_model] def allocationRule := LegalModel.mk
  { source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 40 "1"
        "以划拨方式取得土地使用权的，转让房地产时，应当按照国务院规定，报有批准权的人民政府审批。有批准权的人民政府准予转让的，应当由受让方办理土地使用权出让手续，并依照国家有关规定缴纳土地使用权出让金。"
    supporting := [⟨.inEdition ⟨"cn_04_021", "2020-01-01"⟩ 40 "2"
        "以划拨方式取得土地使用权的，转让房地产报批时，有批准权的人民政府按照国务院规定决定可以不办理土地使用权出让手续的，转让方应当按照国务院规定将转让房地产所获收益中的土地收益上缴国家或者作其他处理。", .relatedProvision, "免办时另定转让方义务。"⟩]
    methods := [.literal, .systematic]
    conclusion := "划拨转让须按国务院规定报批。准予且不免办时受让方办理并缴金；免办决定触发转让方按规定上缴土地收益或作其他处理。"
    scopeNote := "明示拒绝与同笔有效免办并存时两项后续义务未决。免办不替代报批，不判断履行。"
    externalFacts := ["划拨转让范围、有权政府决定及是否依法免办。"] }
  allocation

theorem ordinary_allocation (a p w : FactStatus) :
    (allocation a p w).2.1 = .established ↔
      a = .established ∧ p = .established ∧ w = .negated := by
  cases a <;> cases p <;> cases w <;> decide

theorem waiver_switch (p : FactStatus) :
    (allocation .established p .established).1 = .established ∧
    (allocation .established p .established).2 =
      if p = .negated then (.undetermined, .undetermined) else (.negated, .established) := by
  cases p <;> decide

@[legal_model] def contract : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 41 "1"
        "房地产转让，应当签订书面转让合同，合同中应当载明土地使用权取得的方式。"
     methods := [.literal]
     conclusion := "须签订书面合同且在合同中载明取得方式。"
     scopeNote := "仅核房地产转让的两项合同要求，不论出让、划拨，不推断效力。" },
   fun signed stated => signed.and stated⟩

theorem contract_iff (s t : FactStatus) :
    contract.expected s t = .established ↔ s = .established ∧ t = .established :=
  FactStatus.and_eq_established_iff s t

/-! ## 第51、52条。区分分配的先后与价款来源。 -/

/-- 只查划拨抵押的优先受偿前提，缴款须从本次拍卖所得中先行足额缴纳。 -/
@[legal_model] def priorityStep (allocatedMortgage lawfulAuction paidFirst : FactStatus) :
    FactStatus :=
  if allocatedMortgage = .established then
    if lawfulAuction = .negated ∧ paidFirst = .established then .undetermined
    else lawfulAuction.and paidFirst
  else .undetermined

@[legal_model] def priorityRule := LegalModel.mk
  { source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 51 "1"
        "设定房地产抵押权的土地使用权是以划拨方式取得的，依法拍卖该房地产后，应当从拍卖所得的价款中缴纳相当于应缴纳的土地使用权出让金的款额后，抵押权人方可优先受偿。"
    methods := [.literal]
    conclusion := "依法拍卖且已从价款先缴出让金相当额，才满足本条顺序。"
    scopeNote := "尚未拍卖却称从该次价款缴款时未决。满足顺序不保证有余款或享有其他优先权。"
    externalFacts := ["划拨抵押事实、依法拍卖及先缴事实。"] }
  priorityStep

theorem priority_iff (a sale paid : FactStatus) :
    priorityStep a sale paid = .established ↔
      a = .established ∧ sale = .established ∧ paid = .established := by
  cases a <;> cases sale <;> cases paid <;> decide

/-- 分别判断本条排除抵押范围、允许依法同拍、排除新增房价款优先权。 -/
@[legal_model] def additions (afterSigning auctionNeeded : FactStatus) :
    FactStatus × FactStatus × FactStatus :=
  if afterSigning = .established then (.established, auctionNeeded, .established)
  else (.undetermined, .undetermined, .undetermined)

@[legal_model] def additionsRule := LegalModel.mk
  { source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 52 "1"
        "房地产抵押合同签订后，土地上新增的房屋不属于抵押财产。需要拍卖该抵押的房地产时，可以依法将土地上新增的房屋与抵押财产一同拍卖，但对拍卖新增房屋所得，抵押权人无权优先受偿。"
    methods := [.literal]
    conclusion := "签约后新增房屋排除在抵押财产之外。需要拍卖抵押房地产时可依法同拍，新增房所得仍排除优先受偿。"
    scopeNote := "按该抵押合同核查。未确认是签约后新增房屋时不反推其属于抵押财产。" }
  additions

/-- 同拍许可须有拍卖需要，新增房价款的排除不依赖该需要。 -/
theorem separate_proceeds (added need : FactStatus) :
    (additions added need = (.established, .established, .established) ↔
      added = .established ∧ need = .established) ∧
    (added = .established → (additions added need).2.2 = .established) := by
  cases added <;> cases need <;> decide

example :
    priorityStep .established .established .established = .established ∧
    additions .established .established = (.established, .established, .established) := by
  decide

/-! ## 第62条。抵押登记与处分后取得两权的过户登记分别核查。 -/

@[legal_model] def registration (mortgage landFromDisposal houseFromDisposal : FactStatus) :
    FactStatus × FactStatus :=
  if mortgage = .negated ∧
      (landFromDisposal = .established ∨ houseFromDisposal = .established) then
    (.undetermined, .undetermined)
  else (mortgage, landFromDisposal.and houseFromDisposal)

@[legal_model] def registrationRule := LegalModel.mk
  { source := .inEdition ⟨"cn_04_021", "2020-01-01"⟩ 62 "1"
        "房地产抵押时，应当向县级以上地方人民政府规定的部门办理抵押登记。"
    supporting := [⟨.inEdition ⟨"cn_04_021", "2020-01-01"⟩ 62 "2"
        "因处分抵押房地产而取得土地使用权和房屋所有权的，应当依照本章规定办理过户登记。", .relatedProvision, "因处分取得两权时另办过户。"⟩]
    methods := [.literal, .systematic]
    conclusion := "抵押时向县级以上地方人民政府规定的部门办理抵押登记。处分同一抵押房地产取得两权时依本章办理过户登记。"
    scopeNote := "仅输出两项义务的触发，不查登记完成。首项核查当时是否发生抵押，后项不以当前仍存抵押为条件。否认曾有抵押却确认因其处分取得权利时均未决。"
    externalFacts := ["抵押事件、同一受让人因同一处分分别取得两权的事实。"] }
  registration

theorem conveyance_iff (m l h : FactStatus) :
    (registration m l h).2 = .established ↔
      m ≠ .negated ∧ l = .established ∧ h = .established := by
  cases m <;> cases l <;> cases h <;> decide

theorem inconsistent_disposal (l h : FactStatus)
    (e : l = .established ∨ h = .established) :
    registration .negated l h = (.undetermined, .undetermined) := by
  simp [registration, e]

example :
    allocation .established .negated .established = (.established, .undetermined, .undetermined) ∧
    priorityStep .established .negated .established = .undetermined ∧
    registration .established .established .undetermined = (.established, .undetermined) := by
  decide

-- 独立核对主引与辅引的条款项路径，防止条号误改而计算结果不变。
example :
    let readings := [causes.reading, idleRule.reading, withinCap.reading, landPapers.reading,
      projects.reading, builtPaper.reading, transferRule.reading, barRule.reading,
      allocationRule.reading, contract.reading, priorityRule.reading, additionsRule.reading,
      registrationRule.reading]
    let path := fun (s : LawSource.SourceText) => (s.provision.article, s.provision.paragraph)
    readings.map (fun r => path r.source) =
      [(26,"1"), (26,"1"), (26,"1"), (39,"1.1"), (39,"1.2"), (39,"2"), (39,"1"),
       (38,"1"), (40,"1"), (41,"1"), (51,"1"), (52,"1"), (62,"1")] ∧
    readings.flatMap (fun r => r.supporting.map (fun x => path x.source)) =
      [(39,"1.1"), (39,"1.2"), (39,"2"), (38,"1.1"), (38,"1.3"), (39,"1"),
       (40,"2"), (62,"2")] := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Administrative.UrbanRealEstate.DevelopmentTransfer
