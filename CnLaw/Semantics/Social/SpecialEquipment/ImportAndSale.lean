import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 特种设备安全法进口许可、中文标识及提前告知
《中华人民共和国特种设备安全法》2013-06-29通过，2014-01-01施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html
-/

namespace CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值否定须有排除原事实的证据"]
private theorem absent (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取有一支成立即成立"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 出厂随附资料与设备显著位置的标识分别核对。 -/
@[legal_model] structure FactoryCheck where
  technicalFile : FactStatus
  display : FactStatus

@[legal_model] def factory :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactoryCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2014-01-01", 21, "1"⟩,
        "特种设备出厂时，应当随附安全技术规范要求的设计文件、产品质量合格证明、安装及使用维护保养说明、监督检验证明等相关技术资料和文件，并在特种设备显著位置设置产品铭牌、安全警示标志及其说明。"⟩
     methods := [.literal]
     conclusion := "按安全技术规范随附资料文件，另核产品铭牌、安全警示标志及其说明均在显著位置。"
     scopeNote := "限出厂时点。随附资料按适用规范认定，保留法条中“等”的开放性。"
     externalFacts := ["设计文件、合格证明、安装及使用维护保养说明、监督检验证明等是否按要求随附。",
       "产品铭牌、安全警示标志及其说明是否各自设在显著位置。"] },
   fun file plate sign explanation => ⟨file, plate.and (sign.and explanation)⟩⟩

theorem display_iff (f p s e : FactStatus) :
    (factory.expected f p s e).display = .established ↔
      p = .established ∧ s = .established ∧ e = .established := by
  simp only [factory, FactStatus.and_eq_established_iff]

theorem incomplete_display :
    (factory.expected .established .established .established .negated).technicalFile =
      .established ∧
    (factory.expected .established .established .established .negated).display =
      .negated := ⟨rfl, rfl⟩

@[legal_model] structure SaleCheck where
  product : FactStatus
  missingSystem : FactStatus

@[legal_model] def sale :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → SaleCheck) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2014-01-01", 27, "1"⟩,
        "特种设备销售单位销售的特种设备，应当符合安全技术规范及相关标准的要求，其设计文件、产品质量合格证明、安装及使用维护保养说明、监督检验证明等相关技术资料和文件应当齐全。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_022", "2014-01-01", 27, "2"⟩,
        "特种设备销售单位应当建立特种设备检查验收和销售记录制度。"⟩, .relatedProvision, "销售单位应建立检查验收和销售记录制度。"⟩]
     conclusion := "销售时核设备是否符合安全技术规范和相关标准及文件是否齐全。另核制度缺失。"
     scopeNote := "限特种设备销售单位。前两款检查不能代替第三款销售禁令的审查。"
     externalFacts := ["设备是否符合安全技术规范、是否符合相关标准、销售时资料文件是否齐全。",
       "销售单位是否建立检查验收和销售记录制度。"] },
   fun safety standards complete hasSystem =>
     ⟨safety.and (standards.and complete), hasSystem.not⟩⟩

theorem product_iff (s t c h : FactStatus) :
    (sale.expected s t c h).product = .established ↔
      s = .established ∧ t = .established ∧ c = .established := by
  simp only [sale, FactStatus.and_eq_established_iff]

theorem system_separate (h : FactStatus) :
    (sale.expected .established .established .established h).product = .established ∧
    ((sale.expected .established .established .established h).missingSystem = .established ↔
      h = .negated) := ⟨rfl, absent h⟩

@[legal_model] def importConditions :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2014-01-01", 30, "1"⟩,
        "进口的特种设备应当符合我国安全技术规范的要求，并经检验合格；需要取得我国特种设备生产许可的，应当取得许可。"⟩
     methods := [.literal]
     conclusion := "符合我国安全技术规范且经检验合格，同时满足不需我国生产许可或已取得许可。"
     scopeNote := "仅核第一款。许可需要性单独认定，不以未查到要求作为不需许可的依据。"
     externalFacts := ["是否符合我国安全技术规范、是否已经检验合格、是否需要及是否已取得我国生产许可。"] },
   fun safety inspected needLicense licensed =>
     safety.and (inspected.and (needLicense.not.or licensed))⟩

theorem import_conditions_iff (s i n l : FactStatus) :
    importConditions.expected s i n l = .established ↔
      s = .established ∧ i = .established ∧ (n = .negated ∨ l = .established) := by
  simp only [importConditions, FactStatus.and_eq_established_iff, either, absent]

theorem missing_license (n : FactStatus) :
    importConditions.expected .established .established n .negated = n.not := by
  cases n <;> rfl

theorem inspection_independent (n l : FactStatus) :
    importConditions.expected .established .negated n l = .negated := rfl

@[legal_model] structure Language where
  instructions : FactStatus
  nameplate : FactStatus
  warning : FactStatus
  explanation : FactStatus

@[legal_model] def importedFiles :
    LegalModel (FactStatus → Language → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2014-01-01", 30, "2"⟩,
        "进口特种设备随附的技术资料和文件应当符合本法第二十一条的规定，其安装及使用维护保养说明、产品铭牌、安全警示标志及其说明应当采用中文。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨factory.reading.source, .relatedProvision, "随附技术资料和文件的法定标准。"⟩]
     conclusion := "随附资料文件须符合第21条，安装及使用维护保养说明、铭牌、安全警示标志及其说明均须采用中文。"
     scopeNote := "文件是否满足第21条按进口时点核验。不把明列项目的中文要求扩及所有设计文件。"
     externalFacts := ["进口随附资料是否符合第21条、四类明列内容是否分别采用中文。"] },
   fun file l => file.and
     (l.instructions.and (l.nameplate.and (l.warning.and l.explanation)))⟩

theorem files_iff (f : FactStatus) (l : Language) :
    importedFiles.expected f l = .established ↔
      f = .established ∧ l.instructions = .established ∧ l.nameplate = .established ∧
      l.warning = .established ∧ l.explanation = .established := by
  simp only [importedFiles, FactStatus.and_eq_established_iff]

theorem warning_translation :
    importConditions.expected .established .established .negated .negated = .established ∧
    importedFiles.expected .established
      ⟨.established, .established, .established, .negated⟩ = .negated := ⟨rfl, rfl⟩

@[legal_model] def notice :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2014-01-01", 31, "1"⟩,
        "进口特种设备，应当向进口地负责特种设备安全监督管理的部门履行提前告知义务。"⟩
     methods := [.literal]
     conclusion := "须向进口地负责特种设备安全监督管理的部门提前告知。"
     scopeNote := "限一次实际进口，提前告知和对象正确同时核验，不另加固定提前天数。"
     externalFacts := ["该次告知是否在进口前作出、对象是否为进口地法定主管部门。没有告知时提前事实填否。"] },
   fun beforeImport properRecipient => beforeImport.and properRecipient⟩

theorem notice_iff (b r : FactStatus) :
    notice.expected b r = .established ↔ b = .established ∧ r = .established :=
  FactStatus.and_eq_established_iff b r

theorem notice_defects (r : FactStatus) :
    notice.expected .negated r = .negated ∧
    notice.expected .established .negated = .negated := ⟨rfl, rfl⟩

/-- 同一销售单位自行进口，分别核制度缺失与进口告知缺失两个独立事由。 -/
@[legal_model] def correction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_022", "2014-01-01", 82, "2"⟩,
        "违反本法规定，特种设备销售单位未建立检查验收和销售记录制度，或者进口特种设备未履行提前告知义务的，责令改正，处一万元以上十万元以下罚款。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_06_022", "2014-01-01", 27, "2"⟩,
        "特种设备销售单位应当建立特种设备检查验收和销售记录制度。"⟩, .relatedProvision, "销售单位的制度义务。"⟩,
       ⟨notice.reading.source, .relatedProvision, "进口提前告知义务。"⟩]
     conclusion := "销售单位自行进口时，未建立规定制度或未履行进口提前告知义务任一成立，触发责令改正和罚款。"
     scopeNote := "只核第二款共同场景下的处罚事由，不判罚款具体数额、是否并罚或其他主体。"
     externalFacts := ["同一销售单位是否建立规定制度、是否在进口前告知、是否告知进口地法定主管部门。"] },
   fun hasSystem beforeImport properRecipient =>
     hasSystem.not.or (notice.expected beforeImport properRecipient).not⟩

theorem correction_iff (h b r : FactStatus) :
    correction.expected h b r = .established ↔
      h = .negated ∨ b = .negated ∨ r = .negated := by
  have failed (x y : FactStatus) : x.and y = .negated ↔ x = .negated ∨ y = .negated := by
    cases x <;> cases y <;> decide
  simp only [correction, notice, either, absent, failed]

theorem grounds_separate :
    correction.expected .negated .established .established = .established ∧
    correction.expected .established .established .negated = .established ∧
    correction.expected .established .established .undetermined = .undetermined ∧
    correction.expected .established .established .established = .negated :=
  ⟨rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.Social.SpecialEquipment.ImportAndSale
