import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.CivilCommercial.Company.Transactions
import CnLaw.Semantics.CivilCommercial.Company.CreditorNotice

/-!
# 股份公司为减资收购本公司股份时的证据交叉核对

《公司法》2023 年修订，2024 年 7 月 1 日起施行。只看同一非上市股份公司、
同一普通非同比减资事项、同一被通知债权人。核对所列证据是否全为正面，
不判断协议效力、债权人保护是否完成、减资完成或回购请求能否得到支持。
-/

namespace CnLaw.Semantics.CompanyLaw.ReductionRepurchase
open CreditorNotice

/-- 所有字段均须显式传入。适用范围、是否具备非同比减资依据及收购决议
均需另查。类别清单须涵盖章程要求，只有核明无需类别表决才填 some []。 -/
@[legal_model]
structure Evidence where
  applicableEdition : Option Bool
  unlistedStockCompany : Option Bool
  ordinaryNonProportionalReduction : Option Bool
  acquisitionForReduction : Option Bool
  statuteOrCharterException : Option Bool
  acquisitionApprovedByShareholders : Option Bool
  general : Option MeetingVotes
  requiredClasses : Option (List Nat)
  ballot : Nat → Option MeetingVotes
  notice : Option Event
  publicationEvent : Option Event

/-- S1 清单未明与核实清单为空有别。 -/
@[legal_model]
def votes (x : Evidence) : Option Bool :=
  x.requiredClasses.bind (fun ids => capitalReductionVotes x.general ids x.ballot)

/-- S2 针对普通减资，分别保留无记录、日期未决、迟延和及时。 -/
@[legal_model]
def times (x : Evidence) : Option Timing × Option Timing :=
  (x.notice.bind (individualNotice .reduction), x.publicationEvent.map (publication .reduction))

/-- S3 只问所列证据是否共同满足。false 含范围外、反证及未知，不作实体否定。
分别核查两项决议内容，不由减资票数推定收购获批。 -/
@[legal_model]
def documented (x : Evidence) : Bool :=
  decide (x.applicableEdition = some true ∧ x.unlistedStockCompany = some true ∧
    x.ordinaryNonProportionalReduction = some true ∧ x.acquisitionForReduction = some true ∧
    x.statuteOrCharterException = some true ∧ x.acquisitionApprovedByShareholders = some true ∧
    votes x = some true ∧ times x = (some .timely, some .timely))

theorem documented_iff (x : Evidence) :
    documented x = true ↔
      x.applicableEdition = some true ∧ x.unlistedStockCompany = some true ∧
      x.ordinaryNonProportionalReduction = some true ∧ x.acquisitionForReduction = some true ∧
      x.statuteOrCharterException = some true ∧ x.acquisitionApprovedByShareholders = some true ∧
      votes x = some true ∧ times x = (some .timely, some .timely) := by
  simp only [documented, decide_eq_true_eq]

theorem unknown_roster (x : Evidence) (h : x.requiredClasses = none) :
    votes x = none ∧ documented x = false := by
  simp [documented, votes, h]

theorem incomplete_ballot (x : Evidence) (ids : List Nat) (id : Nat)
    (hr : x.requiredClasses = some ids) (hm : id ∈ ids) (hb : x.ballot id = none) :
    votes x = none ∧ documented x = false := by
  simp [documented, votes, hr, missing_class_ballot x.general ids x.ballot id hm hb]

theorem each_meeting (x : Evidence) (ids : List Nat) (g : MeetingVotes)
    (cs : List MeetingVotes) (hr : x.requiredClasses = some ids) (hg : x.general = some g)
    (hn : ids.Nodup) (hm : ids.mapM x.ballot = some cs)
    (gv : g.consistent = true) (cv : cs.all MeetingVotes.consistent = true) :
    votes x = some true ↔
      ∀ v ∈ g :: cs, 0 < v.present ∧ 2 * v.present ≤ 3 * v.yes := by
  simpa [votes, hr, hg] using capital_reduction_all_classes g ids x.ballot cs hn hm gv cv

theorem clocks_required (x : Evidence) (h : documented x = true) :
    (∃ n, x.notice = some n ∧ individualNotice .reduction n = some .timely) ∧
    (∃ p, x.publicationEvent = some p ∧ publication .reduction p = .timely) := by
  have ht := ((documented_iff x).mp h).2.2.2.2.2.2.2
  cases hn : x.notice <;> cases hp : x.publicationEvent <;> simp_all [times]

theorem separate_approvals (x : Evidence)
    (h : x.acquisitionApprovedByShareholders ≠ some true ∨ x.statuteOrCharterException ≠ some true) :
    documented x = false := by
  rcases h with ha | hb
  · simp [documented, ha]
  · simp [documented, hb]

/-- S1–S3 同一组输入逐项变动。迟延、缺证、反证分别保留。 -/
theorem controls :
    let x : Evidence :=
      ⟨some true, some true, some true, some true, some true, some true,
       some ⟨120,90,60⟩, some [1], fun _ => some ⟨3,3,2⟩,
       some ⟨10,some 0,some false⟩, some ⟨30,some 0,some false⟩⟩
    documented x = true ∧
    documented {x with requiredClasses := some []} = true ∧
    documented {x with requiredClasses := none} = false ∧
    votes {x with requiredClasses := some [1,1]} = none ∧
    votes {x with ballot := fun _ => some ⟨3,3,1⟩} = some false ∧
    documented {x with acquisitionApprovedByShareholders := none} = false ∧
    documented {x with statuteOrCharterException := some false} = false ∧
    documented {x with applicableEdition := none} = false ∧
    documented {x with ordinaryNonProportionalReduction := some false} = false ∧
    documented {x with notice := some ⟨11,some 0,some false⟩} = false ∧
    documented {x with publicationEvent := some ⟨31,some 0,some false⟩} = false ∧
    times {x with notice := some ⟨10,some 0,none⟩} = (some .unresolved, some .timely) ∧
    times {x with publicationEvent := none} = (some .timely, none) := by decide

@[legal_source] def art116p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2023-12-29", .ordinary 116, "3"⟩
  quotation := "股东会作出修改公司章程、增加或者减少注册资本的决议，以及公司合并、分立、解散或者变更公司形式的决议，应当经出席会议的股东所持表决权的三分之二以上通过。"

@[legal_source] def art146p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2023-12-29", .ordinary 146, "1"⟩
  quotation := "发行类别股的公司，有本法第一百一十六条第三款规定的事项等可能影响类别股股东权利的，除应当依照第一百一十六条第三款的规定经股东会决议外，还应当经出席类别股股东会议的股东所持表决权的三分之二以上通过。"

@[legal_source] def art146p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2023-12-29", .ordinary 146, "2"⟩
  quotation := "公司章程可以对需经类别股股东会议决议的其他事项作出规定。"

@[legal_source] def art162p1i1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2023-12-29", .ordinary 162, "1.1"⟩
  quotation := "（一）减少公司注册资本；"

@[legal_source] def art162p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2023-12-29", .ordinary 162, "2"⟩
  quotation := "公司因前款第一项、第二项规定的情形收购本公司股份的，应当经股东会决议；公司因前款第三项、第五项、第六项规定的情形收购本公司股份的，可以按照公司章程或者股东会的授权，经三分之二以上董事出席的董事会会议决议。"

@[legal_source] def art224p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2023-12-29", .ordinary 224, "2"⟩
  quotation := "公司应当自股东会作出减少注册资本决议之日起十日内通知债权人，并于三十日内在报纸上或者国家企业信用信息公示系统公告。债权人自接到通知之日起三十日内，未接到通知的自公告之日起四十五日内，有权要求公司清偿债务或者提供相应的担保。"

@[legal_source] def art224p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_007", "2023-12-29", .ordinary 224, "3"⟩
  quotation := "公司减少注册资本，应当按照股东出资或者持有股份的比例相应减少出资额或者股份，法律另有规定、有限责任公司全体股东另有约定或者股份有限公司章程另有规定的除外。"

@[legal_model]
def votesBinding : LegalModel (Evidence → Option Bool) where
  reading := {
    source := art116p3
    methods := [.literal, .systematic]
    conclusion := "同一减资议案按股东会和各需表决类别分别核出席票权的三分之二。"
    supporting := [
      ⟨art146p1, .relatedProvision, "可能影响类别股权利的，另核类别表决。"⟩,
      ⟨art146p2, .relatedProvision, "需核章程增加的事项。"⟩]
    scopeNote := "只核法定票数门槛，已知零出席不算通过。"
    externalFacts := ["同一议案的全部应表决类别、合法票权及会议记录。"] }
  expected := votes

@[legal_model]
def timesBinding : LegalModel (Evidence → Option Timing × Option Timing) where
  reading := {
    source := art224p2
    methods := [.literal]
    conclusion := "同一普通减资决议日起分别核十日内通知和三十日内公告。"
    scopeNote := "单一债权人的通知与该次公告，沿用 CreditorNotice 的通常计日和末日规则。"
    assumptions := ["非弥亏减资，行为不早于决议，无特别计时规则。"]
    externalFacts := ["通知对象和行为、公告方式、日期、各自顺延日数与末日截止时刻。"] }
  expected := times

@[legal_model]
def documentedBinding : LegalModel (Evidence → Bool) where
  reading := {
    source := art162p2
    methods := [.literal, .systematic]
    conclusion := "为普通非同比减资收购本公司股份，分别核收购决议、非同比依据、减资票数和通知公告期限的正面证据。"
    supporting := [
      ⟨art162p1i1, .relatedProvision, "仅看为减少注册资本收购的情形。"⟩,
      ⟨art224p3, .relatedProvision, "股份公司偏离比例需核法律或章程另有规定。"⟩,
      ⟨art116p3, .relatedProvision, "减资议案的股东会特别多数。"⟩,
      ⟨art146p1, .relatedProvision, "可能影响类别股股东权利时另需类别表决。"⟩,
      ⟨art146p2, .relatedProvision, "保留章程增列情形。"⟩,
      ⟨art224p2, .relatedProvision, "仅核通知、公告两项时限。"⟩]
    scopeNote := "非上市股份公司同一事项，只核所列证据。未满足不推定违法，满足也不推定可履行。"
    assumptions := ["分别核查两项内容，不推断会议次数或决议形式。"]
    externalFacts := ["适法时点、主体、目的、减资类型、法律或章程依据、收购决议内容及两项子核验的事实。"] }
  expected := documented

end CnLaw.Semantics.CompanyLaw.ReductionRepurchase
