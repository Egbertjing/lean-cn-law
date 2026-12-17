import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国现役军官法》平时任职、服现役和到龄退役
2000-12-28 第二次修正。第14–16、43–44、46条。只核该版文本，改革期间适用另查。
https://tyjrt.jl.gov.cn/gk/zcfg2022/zh_415516/202207/t20220712_8508043.html
先按款项列出职务与整岁或整年，再判断特殊岗位、延长和到龄义务。
职务按已核实的平时现役军官身份归类，未核、矛盾、范围外均传 none。
-/
namespace CnLaw.Semantics.Administrative.ActiveOfficers.Service
open CnLaw CnLaw.Organization

/-- 前十二类限军事、政治、后勤、装备军官。正副职仅在影响本题时分列。 -/
@[legal_model, legal_non_action] inductive Post where
  | platoon | deputyCompany | company | deputyBattalion | battalion
  | deputyRegiment | regiment | division | deputyCorps | corps | deputyRegion | region
  | junior | middle | senior
  deriving DecidableEq, Repr

@[legal_model] def combat1 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "1.1"
        "担任排级职务的，三十岁；"
     methods := [.literal]
     conclusion := "按作战部队平时任职年龄取整岁，未区分正副时同龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.platoon, 30)]⟩

@[legal_model] def combat1Terms : LegalModel.EnumerationMapping combat1 where
  entries := [("担任排级职务的，三十岁", [(.platoon, 30)])]

@[legal_model] def combat2 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "1.2"
        "担任连级职务的，三十五岁；"
     methods := [.literal]
     conclusion := "按作战部队平时任职年龄取整岁，未区分正副时同龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.deputyCompany, 35), (.company, 35)]⟩

@[legal_model] def combat2Terms : LegalModel.EnumerationMapping combat2 where
  entries := [("担任连级职务的，三十五岁", [(.deputyCompany, 35), (.company, 35)])]

@[legal_model] def combat3 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "1.3"
        "担任营级职务的，四十岁；"
     methods := [.literal]
     conclusion := "按作战部队平时任职年龄取整岁，未区分正副时同龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.deputyBattalion, 40), (.battalion, 40)]⟩

@[legal_model] def combat3Terms : LegalModel.EnumerationMapping combat3 where
  entries := [("担任营级职务的，四十岁", [(.deputyBattalion, 40), (.battalion, 40)])]

@[legal_model] def combat4 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "1.4"
        "担任团级职务的，四十五岁；"
     methods := [.literal]
     conclusion := "按作战部队平时任职年龄取整岁，未区分正副时同龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.deputyRegiment, 45), (.regiment, 45)]⟩

@[legal_model] def combat4Terms : LegalModel.EnumerationMapping combat4 where
  entries := [("担任团级职务的，四十五岁", [(.deputyRegiment, 45), (.regiment, 45)])]

@[legal_model] def combat5 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "1.5"
        "担任师级职务的，五十岁；"
     methods := [.literal]
     conclusion := "按作战部队平时任职年龄取整岁，未区分正副时同龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.division, 50)]⟩

@[legal_model] def combat5Terms : LegalModel.EnumerationMapping combat5 where
  entries := [("担任师级职务的，五十岁", [(.division, 50)])]

@[legal_model] def combat6 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "1.6"
        "担任军级职务的，五十五岁；"
     methods := [.literal]
     conclusion := "按作战部队平时任职年龄取整岁，未区分正副时同龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.deputyCorps, 55), (.corps, 55)]⟩

@[legal_model] def combat6Terms : LegalModel.EnumerationMapping combat6 where
  entries := [("担任军级职务的，五十五岁", [(.deputyCorps, 55), (.corps, 55)])]

@[legal_model] def combat7 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "1.7"
        "担任大军区级职务的，副职六十三岁，正职六十五岁。"
     methods := [.literal]
     conclusion := "按作战部队平时任职年龄取整岁，未区分正副时同龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.deputyRegion, 63), (.region, 65)]⟩

@[legal_model] def combat7Terms : LegalModel.EnumerationMapping combat7 where
  entries := [("担任大军区级职务的，副职六十三岁，正职六十五岁", [(.deputyRegion, 63), (.region, 65)])]

@[legal_model] def technical1 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 16 "1.1"
        "担任初级专业技术职务的，四十岁；"
     methods := [.literal]
     conclusion := "专业技术职务独立确定平时任职基准年龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.junior, 40)]⟩

@[legal_model] def technical1Terms : LegalModel.EnumerationMapping technical1 where
  entries := [("担任初级专业技术职务的，四十岁", [(.junior, 40)])]

@[legal_model] def technical2 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 16 "1.2"
        "担任中级专业技术职务的，五十岁；"
     methods := [.literal]
     conclusion := "专业技术职务独立确定平时任职基准年龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.middle, 50)]⟩

@[legal_model] def technical2Terms : LegalModel.EnumerationMapping technical2 where
  entries := [("担任中级专业技术职务的，五十岁", [(.middle, 50)])]

@[legal_model] def technical3 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 16 "1.3"
        "担任高级专业技术职务的，六十岁。"
     methods := [.literal]
     conclusion := "专业技术职务独立确定平时任职基准年龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.senior, 60)]⟩

@[legal_model] def technical3Terms : LegalModel.EnumerationMapping technical3 where
  entries := [("担任高级专业技术职务的，六十岁", [(.senior, 60)])]

@[legal_model] def ordinaryMin1 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 43 "1.1"
        "担任排级职务的，八年；"
     methods := [.literal]
     conclusion := "按现职取平时服现役最低整年数，不计作本职任期。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.platoon, 8)]⟩

@[legal_model] def ordinaryMin1Terms : LegalModel.EnumerationMapping ordinaryMin1 where
  entries := [("担任排级职务的，八年", [(.platoon, 8)])]

@[legal_model] def ordinaryMin2 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 43 "1.2"
        "担任连级职务的，副职十年，正职十二年；"
     methods := [.literal]
     conclusion := "按现职取平时服现役最低整年数，不计作本职任期。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.deputyCompany, 10), (.company, 12)]⟩

@[legal_model] def ordinaryMin2Terms : LegalModel.EnumerationMapping ordinaryMin2 where
  entries := [("担任连级职务的，副职十年，正职十二年", [(.deputyCompany, 10), (.company, 12)])]

@[legal_model] def ordinaryMin3 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 43 "1.3"
        "担任营级职务的，副职十四年，正职十六年；"
     methods := [.literal]
     conclusion := "按现职取平时服现役最低整年数，不计作本职任期。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.deputyBattalion, 14), (.battalion, 16)]⟩

@[legal_model] def ordinaryMin3Terms : LegalModel.EnumerationMapping ordinaryMin3 where
  entries := [("担任营级职务的，副职十四年，正职十六年", [(.deputyBattalion, 14), (.battalion, 16)])]

@[legal_model] def ordinaryMin4 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 43 "1.4"
        "担任团级职务的，副职十八年，正职二十年。"
     methods := [.literal]
     conclusion := "按现职取平时服现役最低整年数，不计作本职任期。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.deputyRegiment, 18), (.regiment, 20)]⟩

@[legal_model] def ordinaryMin4Terms : LegalModel.EnumerationMapping ordinaryMin4 where
  entries := [("担任团级职务的，副职十八年，正职二十年", [(.deputyRegiment, 18), (.regiment, 20)])]

@[legal_model] def technicalMin1 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 44 "1.1"
        "担任初级专业技术职务的，十二年；"
     methods := [.literal]
     conclusion := "按专业技术职务等级取平时服现役最低整年数。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.junior, 12)]⟩

@[legal_model] def technicalMin1Terms : LegalModel.EnumerationMapping technicalMin1 where
  entries := [("担任初级专业技术职务的，十二年", [(.junior, 12)])]

@[legal_model] def technicalMin2 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 44 "1.2"
        "担任中级专业技术职务的，十六年；"
     methods := [.literal]
     conclusion := "按专业技术职务等级取平时服现役最低整年数。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.middle, 16)]⟩

@[legal_model] def technicalMin2Terms : LegalModel.EnumerationMapping technicalMin2 where
  entries := [("担任中级专业技术职务的，十六年", [(.middle, 16)])]

@[legal_model] def technicalMin3 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 44 "1.3"
        "担任高级专业技术职务的，二十年。"
     methods := [.literal]
     conclusion := "按专业技术职务等级取平时服现役最低整年数。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.senior, 20)]⟩

@[legal_model] def technicalMin3Terms : LegalModel.EnumerationMapping technicalMin3 where
  entries := [("担任高级专业技术职务的，二十年", [(.senior, 20)])]

@[legal_model] def direct1 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 46 "2.1"
        "担任正团职职务的，五十岁；"
     methods := [.literal]
     conclusion := "服现役年龄直接由本项确定，不随任职年龄变动。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.regiment, 50)]⟩

@[legal_model] def direct1Terms : LegalModel.EnumerationMapping direct1 where
  entries := [("担任正团职职务的，五十岁", [(.regiment, 50)])]

@[legal_model] def direct2 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 46 "2.2"
        "担任师级职务的，五十五岁；"
     methods := [.literal]
     conclusion := "服现役年龄直接由本项确定，不随任职年龄变动。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.division, 55)]⟩

@[legal_model] def direct2Terms : LegalModel.EnumerationMapping direct2 where
  entries := [("担任师级职务的，五十五岁", [(.division, 55)])]

@[legal_model] def direct3 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 46 "2.3"
        "担任军级职务的，副职五十八岁，正职六十岁；"
     methods := [.literal]
     conclusion := "服现役年龄直接由本项确定，不随任职年龄变动。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.deputyCorps, 58), (.corps, 60)]⟩

@[legal_model] def direct3Terms : LegalModel.EnumerationMapping direct3 where
  entries := [("担任军级职务的，副职五十八岁，正职六十岁", [(.deputyCorps, 58), (.corps, 60)])]

@[legal_model] def outside1 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 15 "1"
        "正团职军官，任职的最高年龄为五十岁"
     methods := [.literal]
     conclusion := "作战部队以外的正团、师、军职分别取明定年龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.regiment, 50)]⟩

@[legal_model] def outside1Terms : LegalModel.EnumerationMapping outside1 where
  entries := [("正团职军官，任职的最高年龄为五十岁", [(.regiment, 50)])]

@[legal_model] def outside2 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 15 "1"
        "师级职务军官，任职的最高年龄为五十五岁"
     methods := [.literal]
     conclusion := "作战部队以外的正团、师、军职分别取明定年龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.division, 55)]⟩

@[legal_model] def outside2Terms : LegalModel.EnumerationMapping outside2 where
  entries := [("师级职务军官，任职的最高年龄为五十五岁", [(.division, 55)])]

@[legal_model] def outside3 : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 15 "1"
        "副军职和正军职军官，任职的最高年龄分别为五十八岁和六十岁。"
     methods := [.literal]
     conclusion := "作战部队以外的正团、师、军职分别取明定年龄。"
     scopeNote := "只取本项基准，具体职务归类另核。" },
   [(.deputyCorps, 58), (.corps, 60)]⟩

@[legal_model] def outside3Terms : LegalModel.EnumerationMapping outside3 where
  entries := [("副军职和正军职军官，任职的最高年龄分别为五十八岁和六十岁", [(.deputyCorps, 58), (.corps, 60)])]

/-! ## 任职基准及特殊岗位 -/

@[legal_model] def combatBase : LegalModel (Post → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "1"
        "作战部队的军事、政治、后勤、装备军官平时任职的最高年龄分别为："
     methods := [.literal]
     conclusion := "合并同款七项，专业技术职务不在此表。"
     scopeNote := "仅平时基准，未计特殊岗位或延长。" },
   fun p => (combat1.expected ++ combat2.expected ++ combat3.expected ++ combat4.expected ++
     combat5.expected ++ combat6.expected ++ combat7.expected).lookup p⟩

@[legal_model] def outsideBase : LegalModel (Post → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 15 "1"
        "作战部队以外单位的副团职以下军官和大军区级职务军官，任职的最高年龄依照本法第十四条第一款的相应规定执行"
     methods := [.literal, .systematic]
     supporting := [⟨combatBase.reading.source, .relatedProvision, "仅转引第一款基准。"⟩]
     conclusion := "副团职以下含副团职。先查本条明定值，其余普通职务转引。"
     scopeNote := "特殊岗位能否另用第十四条第二款由后续判断分列。" },
   fun p => (outside1.expected ++ outside2.expected ++ outside3.expected).lookup p <|>
     combatBase.expected p⟩

@[legal_model] def shipAges : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "2"
        "在舰艇上服役的营级和团级职务军官，任职的最高年龄分别为四十五岁和五十岁"
     methods := [.literal]
     conclusion := "舰艇两级依次为45和50岁。"
     scopeNote := "按职务配对，是否符合适用条件另判。" },
   [(.deputyBattalion, 45), (.battalion, 45), (.deputyRegiment, 50), (.regiment, 50)]⟩

@[legal_model] def shipAgesTerms : LegalModel.EnumerationMapping shipAges where
  entries := [("营级", [(.deputyBattalion, 45), (.battalion, 45)]),
    ("团级", [(.deputyRegiment, 50), (.regiment, 50)])]

@[legal_model] def flightAges : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "2"
        "从事飞行的团级职务军官，任职的最高年龄为五十岁"
     methods := [.literal]
     conclusion := "飞行仅列团级。"
     scopeNote := "按职务配对，是否符合适用条件另判。" },
   [(.deputyRegiment, 50), (.regiment, 50)]⟩

@[legal_model] def flightAgesTerms : LegalModel.EnumerationMapping flightAges where
  entries := [("从事飞行的团级职务军官，任职的最高年龄为五十岁", [(.deputyRegiment, 50), (.regiment, 50)])]

/-- 两种文义假设。true 表示第二款按岗位独立适用，false 表示承接第一款作战部队限制。
输入依次为读法、职务、作战部队、舰艇、飞行。 -/
@[legal_model] def basicAge :
    LegalModel (Bool → Post → FactStatus → FactStatus → FactStatus → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "2"
        "在舰艇上服役的营级和团级职务军官，任职的最高年龄分别为四十五岁和五十岁；从事飞行的团级职务军官，任职的最高年龄为五十岁。"
     methods := [.literal, .systematic]
     supporting := [⟨outsideBase.reading.source, .relatedProvision, "第十五条只明引第一款，第二款未重述单位限制。"⟩]
     conclusion := "舰艇营级取45，舰艇或飞行团级取50。并列检验第二款的单位范围。"
     scopeNote := "不推定现实中存在特定编制。专业技术职务另查。"
     externalFacts := ["单位属性、舰艇服役、从事飞行。"] },
   fun independent p combat ship flight =>
     let shipAge := shipAges.expected.lookup p
     let flightAge := flightAges.expected.lookup p
     let special := (if shipAge.isSome then ship else FactStatus.negated).or
       (if flightAge.isSome then flight else FactStatus.negated)
     let modified := shipAge <|> flightAge
     let choose := fun (base : Option Nat) => match special with
       | .established => modified
       | .negated => base
       | .undetermined => if base == modified then base else none
     let inside := choose (combatBase.expected p)
     let outside := if independent then choose (outsideBase.expected p) else outsideBase.expected p
     match combat with
     | .established => inside
     | .negated => outside
     | .undetermined => if inside == outside then inside else none⟩

theorem outside_divergence (flight : FactStatus) :
    basicAge.expected true .deputyRegiment .negated .established flight = some 50 ∧
    basicAge.expected false .deputyRegiment .negated .established flight = some 45 ∧
    basicAge.expected true .battalion .negated .established flight = some 45 ∧
    basicAge.expected false .battalion .negated .established flight = some 40 := by
  cases flight <;> decide

theorem regiment_special (r : Bool) (s f : FactStatus) :
    basicAge.expected r .regiment .established s f = some 50 ↔
      s = .established ∨ f = .established := by
  cases r <;> cases s <;> cases f <;> decide

theorem outside_referral :
    outsideBase.expected .deputyRegiment = some 45 ∧ outsideBase.expected .regiment = some 50 ∧
    outsideBase.expected .division = some 55 ∧ outsideBase.expected .deputyCorps = some 58 ∧
    outsideBase.expected .corps = some 60 ∧ outsideBase.expected .deputyRegion = some 63 ∧
    outsideBase.expected .region = some 65 := by decide

/-! ## 延长与任职年龄。0 表示确认未延长，正数须核定少数工作需要和依权限批准的适当幅度。 -/

@[legal_model] def limits : LegalModel (List (Post × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "3"
        "师级和正军职军官延长的年龄最多不得超过五岁，副军职军官延长的年龄最多不得超过三岁"
     methods := [.literal]
     conclusion := "分列五岁和三岁两种上限。"
     scopeNote := "按职务配对，是否符合适用条件另判。" },
   [(.division, 5), (.corps, 5), (.deputyCorps, 3)]⟩

@[legal_model] def limitsTerms : LegalModel.EnumerationMapping limits where
  entries := [("师级和正军职军官延长的年龄最多不得超过五岁", [(.division, 5), (.corps, 5)]),
    ("副军职军官延长的年龄最多不得超过三岁", [(.deputyCorps, 3)])]

@[legal_model] def extensionCap : LegalModel (Post → FactStatus → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 14 "3"
        "作战部队的师级和军级职务军官，少数工作需要的，按照任免权限经过批准，任职的最高年龄可以适当延长，但是师级和正军职军官延长的年龄最多不得超过五岁，副军职军官延长的年龄最多不得超过三岁。"
     methods := [.literal]
     conclusion := "作战部队师级和正军职上限五岁，副军职三岁。"
     scopeNote := "只给本款幅度，未给出幅度不推断其他法源。" },
   fun p c => if c == .established then limits.expected.lookup p else none⟩

@[legal_model] def technicalBase : LegalModel (Post → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 16 "1"
        "专业技术军官平时任职的最高年龄分别为："
     methods := [.literal]
     conclusion := "合并本款三项，不因单位不同而改变。"
     scopeNote := "未计高级专业技术职务的延长。" },
   fun p => (technical1.expected ++ technical2.expected ++ technical3.expected).lookup p⟩

@[legal_model] def increment :
    LegalModel (Post → FactStatus → Option Nat → FactStatus → FactStatus → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 16 "2"
        "担任高级专业技术职务的军官，少数工作需要的，按照任免权限经过批准，任职的最高年龄可以适当延长，但是延长的年龄最多不得超过五岁。"
     methods := [.literal, .systematic]
     supporting := [⟨extensionCap.reading.source, .relatedProvision, "同样的工作需要和批准条件，幅度依职务取值。"⟩]
     conclusion := "不得超过包含本数。正增量须同时满足工作需要、批准和幅度限制。"
     scopeNote := "计算可采信的实际增量。缺证、超限或与批准矛盾时不代填上限或零。"
     externalFacts := ["实际延长整岁数、少数工作需要、该幅度适当且按任免权限获批。"] },
   fun p c years need approved => do
     let n ← years
     if n == 0 then return 0
     let cap ← if p == .senior then some 5 else extensionCap.expected p c
     guard (need.and approved == .established && decide (n ≤ cap))
     return n⟩

theorem increment_iff (p : Post) (c need approved : FactStatus) (n : Nat) :
    increment.expected p c (some (n+1)) need approved = some (n+1) ↔
    need = .established ∧ approved = .established ∧
    ((p = .senior ∧ n < 5) ∨
      (c = .established ∧ ((p = .division ∨ p = .corps) ∧ n < 5 ∨
        p = .deputyCorps ∧ n < 3))) := by
  cases p <;> cases c <;>
    simp [increment, extensionCap, limits, List.lookup, BEq.beq, guard, FactStatus.and_eq_established_iff,
      Nat.succ_le_iff, and_assoc] <;> split <;> simp_all [failure]

theorem increment_edges (p : Post) (c : FactStatus) (k : Nat)
    (h : (if p == .senior then some 5 else extensionCap.expected p c) = some k) :
    let applyYears := fun n => increment.expected p c (some n) .established .established
    applyYears (k-1) = some (k-1) ∧ applyYears k = some k ∧ applyYears (k+1) = none := by
  cases p <;> cases c <;> simp [extensionCap, limits, List.lookup, BEq.beq] at h <;> subst k <;> decide

/-- 同一职务的取证。单位、舰艇和飞行只影响相关职务，延长事实只用于任职年龄。 -/
@[legal_model] structure Record where
  post : Option Post
  combat : FactStatus
  ship : FactStatus
  flight : FactStatus
  extra : Option Nat
  need : FactStatus
  approved : FactStatus

@[legal_model] def posting : LegalModel (Bool → Record → Option Nat) :=
  ⟨{ source := technicalBase.reading.source
     methods := [.systematic]
     supporting := [⟨basicAge.reading.source, .relatedProvision, "普通职务另查特殊岗位。"⟩,
       ⟨increment.reading.source, .relatedProvision, "只加经核定的延长幅度。"⟩]
     conclusion := "按职务分别查表，再加实际延长数。"
     scopeNote := "不决定是否批准延长。" },
   fun r x => do
     let p ← x.post
     let base ← technicalBase.expected p <|> basicAge.expected r p x.combat x.ship x.flight
     let n ← increment.expected p x.combat x.extra x.need x.approved
     return base + n⟩

theorem posting_missing (r : Bool) (x : Record) :
    posting.expected r { x with post := none } = none ∧
    posting.expected r { x with extra := none } = none := by
  constructor
  · rfl
  · simp [posting, increment]

/-! ## 服现役的最低年限和最高年龄是两个独立问题 -/

@[legal_model] def minimum : LegalModel (Option Post → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 43 "1"
        "军事、政治、后勤、装备军官平时服现役的最低年限分别为："
     methods := [.literal]
     conclusion := "只查排至团四项，未列职务不填零。"
     scopeNote := "专业技术另查第四十四条。" },
   fun post => post.bind fun p => (ordinaryMin1.expected ++ ordinaryMin2.expected ++
     ordinaryMin3.expected ++ ordinaryMin4.expected).lookup p⟩

@[legal_model] def servedEnough : LegalModel (Option Post → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 44 "1"
        "专业技术军官平时服现役的最低年限分别为："
     methods := [.literal, .systematic]
     supporting := [⟨minimum.reading.source, .relatedProvision, "两类军官分别取最低年限。"⟩]
     conclusion := "最低年限含本数。查不到标准或年数未核则未决。"
     scopeNote := "只判断是否达到年限，不推导准退或禁退。"
     externalFacts := ["已核实计入服现役的完整年数。"] },
   fun post years =>
     let tech := post.bind fun p =>
       (technicalMin1.expected ++ technicalMin2.expected ++ technicalMin3.expected).lookup p
     match minimum.expected post <|> tech, years with
     | some k, some y => .ofBool (decide (k ≤ y))
     | _, _ => .undetermined⟩

theorem ordinary_minima :
    [Post.platoon, .deputyCompany, .company, .deputyBattalion, .battalion,
      .deputyRegiment, .regiment].map (fun p => minimum.expected (some p)) =
      [some 8, some 10, some 12, some 14, some 16, some 18, some 20] := by decide

theorem minimum_edges (p : Post) (k : Nat)
    (h : minimum.expected (some p) = some k ∨ (p = .junior ∧ k = 12) ∨
      (p = .middle ∧ k = 16) ∨ (p = .senior ∧ k = 20)) :
    servedEnough.expected (some p) (some (k-1)) = .negated ∧
    servedEnough.expected (some p) (some k) = .established ∧
    servedEnough.expected (some p) (some (k+1)) = .established := by
  cases p <;> simp +decide [minimum, ordinaryMin1, ordinaryMin2, ordinaryMin3, ordinaryMin4,
    List.lookup, BEq.beq] at h <;> subst k <;> decide

theorem minimum_missing (p : Option Post) (y : Option Nat) :
    servedEnough.expected p none = .undetermined ∧
    servedEnough.expected none y = .undetermined ∧
    servedEnough.expected (some .division) y = .undetermined := by
  refine ⟨?_, rfl, rfl⟩
  cases p with
  | none => rfl
  | some p => cases p <;> rfl

@[legal_model] def serviceAge : LegalModel (Bool → Record → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 46 "2.4"
        "担任其他职务的，服现役的最高年龄与任职的最高年龄相同。"
     methods := [.literal, .systematic]
     supporting := [⟨posting.reading.source, .relatedProvision, "其他职务取个案适用的任职年龄。"⟩]
     conclusion := "先查前三项，只有其他职务随任职年龄变动。"
     scopeNote := "按适用的任职上限已计合法延长的读法，不推算退役日期。" },
   fun r x => x.post.bind fun p =>
     (direct1.expected ++ direct2.expected ++ direct3.expected).lookup p <|> posting.expected r x⟩

@[legal_model] def ageDuty : LegalModel (Bool → Record → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_014", "2000-12-28"⟩ 46 "1"
        "军官达到平时服现役的最高年龄的，应当退出现役。"
     methods := [.literal, .systematic]
     supporting := [⟨serviceAge.reading.source, .relatedProvision, "取第二款分流结果。"⟩]
     conclusion := "达到包括恰满，超过后仍已达到。"
     scopeNote := "只判断本款义务，不合并其他退役事由或批准程序。"
     externalFacts := ["已核实的周岁年龄。"] },
   fun r x age => match serviceAge.expected r x, age with
     | some k, some a => .ofBool (decide (k ≤ a))
     | _, _ => .undetermined⟩

theorem direct_ages (r : Bool) (x : Record) :
    serviceAge.expected r { x with post := some .regiment } = some 50 ∧
    serviceAge.expected r { x with post := some .division } = some 55 ∧
    serviceAge.expected r { x with post := some .deputyCorps } = some 58 ∧
    serviceAge.expected r { x with post := some .corps } = some 60 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem regiment_gap (r : Bool) (n a : FactStatus) :
    let x : Record := ⟨some .regiment, .established, .negated, .negated, some 0, n, a⟩
    posting.expected r x = some 45 ∧ ageDuty.expected r x (some 45) = .negated ∧
    ageDuty.expected r x (some 50) = .established := by
  cases r <;> exact ⟨rfl, rfl, rfl⟩

theorem divergence_reaches_duty (flight : FactStatus) (a : Nat) (lo : 45 ≤ a) (hi : a < 50) :
    let x : Record := ⟨some .deputyRegiment, .negated, .established, flight,
      some 0, .undetermined, .undetermined⟩
    ageDuty.expected true x (some a) = .negated ∧
    ageDuty.expected false x (some a) = .established := by
  change FactStatus.ofBool (decide (50 ≤ a)) = _ ∧ FactStatus.ofBool (decide (45 ≤ a)) = _
  simp [lo, Nat.not_le.mpr hi, FactStatus.ofBool]

theorem senior_extension (r : Bool) (x : Record) (n : Nat) (h : n ≤ 5) :
    serviceAge.expected r { x with post := some .senior, extra := some n, need := .established, approved := .established } = some (60+n) := by
  change (increment.expected .senior x.combat (some n) .established .established).bind
    (fun i => some (60+i)) = _
  by_cases z : n = 0
  · subst n; rfl
  simp [increment, h, z, guard, FactStatus.and]

theorem duty_edges (r : Bool) (x : Record) (k : Nat)
    (h : serviceAge.expected r x = some (k+1)) :
    ageDuty.expected r x (some k) = .negated ∧
    ageDuty.expected r x (some (k+1)) = .established ∧
    ageDuty.expected r x (some (k+2)) = .established := by
  simp [ageDuty, h, Nat.not_succ_le_self, FactStatus.ofBool]

theorem duty_unknown (r : Bool) (x : Record) (a : Option Nat) :
    ageDuty.expected r x a = .undetermined ↔ serviceAge.expected r x = none ∨ a = none := by
  unfold ageDuty
  cases h : serviceAge.expected r x <;> cases a <;> simp [h]
  unfold FactStatus.ofBool
  split <;> simp

theorem other_missing (r : Bool) (x : Record) (p : Post)
    (h : p ≠ .regiment ∧ p ≠ .division ∧ p ≠ .deputyCorps ∧ p ≠ .corps) :
    serviceAge.expected r { x with post := some p, extra := none } = none := by
  have m := (posting_missing r { x with post := some p }).2
  cases p <;> first | exact m | simp at h

theorem technical_baselines (r : Bool) (x : Record) :
    let age := fun p => serviceAge.expected r { x with post := some p, extra := some 0 }
    age .junior = some 40 ∧ age .middle = some 50 ∧ age .senior = some 60 := by
  exact ⟨rfl, rfl, rfl⟩

example : ageDuty.expected true
    ⟨some .senior, .negated, .negated, .negated, some 5, .established, .undetermined⟩
    (some 60) = .undetermined := by decide

-- 第15条仅转引相应职务。核对第14条第一款完整基准表的条号、项次和数值，防止误挂到第15条。
example :
    [combat1, combat2, combat3, combat4, combat5, combat6, combat7].map
      (fun m => (m.reading.source.provision.article, m.reading.source.provision.paragraph,
        m.expected.map Prod.snd)) =
    [(14, "1.1", [30]), (14, "1.2", [35, 35]), (14, "1.3", [40, 40]),
     (14, "1.4", [45, 45]), (14, "1.5", [50]), (14, "1.6", [55, 55]),
     (14, "1.7", [63, 65])] := by decide

-- 不清楚是否在舰艇服役时，非作战单位正团职两条路径同龄，副团职则不能定值。
example :
    basicAge.expected true .regiment .negated .undetermined .negated = some 50 ∧
    basicAge.expected true .deputyRegiment .negated .undetermined .negated = none ∧
    basicAge.expected false .platoon .undetermined .negated .negated = some 30 ∧
    basicAge.expected false .division .undetermined .negated .negated = none := by decide

end CnLaw.Semantics.Administrative.ActiveOfficers.Service
