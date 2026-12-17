import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 车船税的减免权限、纳税地点与车辆手续
《中华人民共和国车船税法》2019-04-23 修正施行
https://shanghai.chinatax.gov.cn/zcfw/zcfgk/ccs/202110/t460471.html
-/

namespace CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling
open CnLaw CnLaw.Organization

@[legal_auxiliary "拆分并列的授权事由或备选地点"]
private theorem anyBasis (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 灾害分支的困难限于由该灾害所致。其他特殊原因及其必要性另行输入。 -/
@[legal_model] def nationalGround :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_044", "2019-04-23", 4, "1"⟩,
        "对节约能源、使用新能源的车船可以减征或者免征车船税；对受严重自然灾害影响纳税困难以及有其他特殊原因确需减税、免税的，可以减征或者免征车船税。具体办法由国务院规定，并报全国人民代表大会常务委员会备案。"⟩
     methods := [.literal]
     conclusion := "节能、新能源、严重自然灾害致纳税困难及其他特殊原因确需减免，分别构成授权事由。"
     scopeNote := "只核对可减免事由，具体办法和备案不在本判断中。"
     externalFacts := ["节约能源、使用新能源、严重自然灾害及因此纳税困难。",
                       "其他特殊原因及由此确需减税或免税。"] },
   fun saving alternative disaster hardship special need =>
     (saving.or alternative).or ((disaster.and hardship).or (special.and need))⟩

theorem national_ground_iff (s a d h p n : FactStatus) :
    nationalGround.expected s a d h p n = .established ↔
      (s = .established ∨ a = .established) ∨
      (d = .established ∧ h = .established) ∨ (p = .established ∧ n = .established) := by
  simp only [nationalGround, anyBasis, FactStatus.and_eq_established_iff]

theorem disaster_needs_hardship (h n : FactStatus) :
    nationalGround.expected .negated .negated .established h .negated n = h := by
  cases h <;> cases n <;> rfl

theorem special_cause_only (n : FactStatus) :
    nationalGround.expected .negated .negated .negated .undetermined .established n = n := by
  cases n <;> rfl

/-- 分开判断公共交通与农村用车两条路径。 -/
@[legal_model] def provincialClass :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_044", "2019-04-23", 5, "1"⟩,
        "省、自治区、直辖市人民政府根据当地实际情况，可以对公共交通车船，农村居民拥有并主要在农村地区使用的摩托车、三轮汽车和低速载货汽车定期减征或者免征车船税。"⟩
     methods := [.literal]
     conclusion := "公共交通车船单独入围。农村车辆须同时满足居民所有、主要使用地及车型范围。"
     scopeNote := "只判定省级政府可定期减免的对象，不判断地方是否实施。"
     externalFacts := ["公共交通车船、农村居民拥有、主要在农村地区使用。",
                       "是否属于摩托车、三轮汽车或低速载货汽车。"] },
   fun transit resident rural motorcycle threeWheeler lowSpeedTruck =>
     let listed := motorcycle.or (threeWheeler.or lowSpeedTruck)
     transit.or (resident.and (rural.and listed))⟩

theorem provincial_class_iff (t r u m w l : FactStatus) :
    provincialClass.expected t r u m w l = .established ↔
      t = .established ∨ r = .established ∧ u = .established ∧
      (m = .established ∨ w = .established ∨ l = .established) := by
  simp only [provincialClass, anyBasis, FactStatus.and_eq_established_iff]

theorem residence_not_enough (u : FactStatus) :
    provincialClass.expected .negated .established u .established .negated .negated = u := by
  cases u <;> rfl

theorem public_transport_independent (r u m w l : FactStatus) :
    provincialClass.expected .established r u m w l = .established := by
  have ok (v : FactStatus) : FactStatus.established.or v = .established := by cases v <;> rfl
  exact ok (r.and (u.and (m.or (w.or l))))

example : provincialClass.expected .negated .established .negated .negated .established .negated = .negated ∧
    provincialClass.expected .negated .established .undetermined .negated .negated .established = .undetermined :=
  by decide

/-- 按一个候选地点核验。登记义务未知时，只有两条路径一致才能给出确定答案。 -/
@[legal_model] def taxLocation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_044", "2019-04-23", 7, "1"⟩,
        "车船税的纳税地点为车船的登记地或者车船税扣缴义务人所在地。依法不需要办理登记的车船，车船税的纳税地点为车船的所有人或者管理人所在地。"⟩
     methods := [.literal]
     conclusion := "一般路径为登记地或扣缴义务人所在地，依法无需登记时改用所有人或管理人所在地。"
     scopeNote := "法规身份待核时取两路径共同确定的结果。未登记的事实本身不证明无需登记。"
     externalFacts := ["是否依法无需办理登记。",
                       "候选地是否分别为登记地、扣缴义务人所在地、所有人所在地、管理人所在地。"] },
   fun waived registry agent owner manager =>
     let general := registry.or agent
     let special := owner.or manager
     match waived with
     | .established => special
     | .negated => general
     | .undetermined => if general = special then general else .undetermined⟩

theorem exempt_from_registration (r a o m : FactStatus) :
    taxLocation.expected .established r a o m = .established ↔
      o = .established ∨ m = .established := anyBasis o m

theorem ordinary_location (r a o m : FactStatus) :
    taxLocation.expected .negated r a o m = .established ↔
      r = .established ∨ a = .established := anyBasis r a

theorem conflicting_locations (r a o m : FactStatus) (diff : r.or a ≠ o.or m) :
    taxLocation.expected .undetermined r a o m = .undetermined := by
  simp only [taxLocation, ite_eq_right diff]

theorem coincident_locations (r a o m : FactStatus) (same : r.or a = o.or m) :
    taxLocation.expected .undetermined r a o m = r.or a := by
  simp only [taxLocation, ite_eq_left same]

example : taxLocation.expected .established .negated .established .negated .negated = .negated ∧
    taxLocation.expected .negated .negated .established .negated .negated = .established :=
  by decide

/-- 依次返回应提交证明、已提交至少一种证明、已提交且经核查。 -/
@[legal_model] def vehicleProcedure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_044", "2019-04-23", 10, "2"⟩,
        "车辆所有人或者管理人在申请办理车辆相关登记、定期检验手续时，应当向公安机关交通管理部门提交依法纳税或者免税证明。公安机关交通管理部门核查后办理相关手续。"⟩
     methods := [.literal]
     conclusion := "申请登记或定期检验须提供纳税或免税证明，核查完成另行判断。"
     scopeNote := "限车辆所有人或管理人向公安机关交通管理部门办理同一次手续。"
     externalFacts := ["登记申请、定期检验申请、有效纳税证明或免税证明的提交情况。",
                       "公安机关交通管理部门是否已经核查该次提交的证明。"] },
   fun registration inspection paid exempt checked =>
     let duty := registration.or inspection
     let provided := duty.and (paid.or exempt)
     (duty, provided, provided.and checked)⟩

theorem submission_trigger (r i p e c : FactStatus) :
    (vehicleProcedure.expected r i p e c).1 = .established ↔
      r = .established ∨ i = .established := anyBasis r i

theorem checked_proof_iff (r i p e c : FactStatus) :
    (vehicleProcedure.expected r i p e c).2.2 = .established ↔
      ((r = .established ∨ i = .established) ∧
        (p = .established ∨ e = .established)) ∧ c = .established := by
  simp only [vehicleProcedure, FactStatus.and_eq_established_iff, anyBasis]

theorem proof_not_verification (c : FactStatus) :
    vehicleProcedure.expected .negated .established .negated .established c =
      (.established, .established, c) := by
  cases c <;> rfl

theorem missing_both_proofs (r i c : FactStatus) :
    vehicleProcedure.expected r i .negated .negated c = (r.or i, .negated, .negated) := by
  cases r <;> cases i <;> cases c <;> rfl

end CnLaw.Semantics.Economic.VehicleVesselTax.ReliefAndFiling
