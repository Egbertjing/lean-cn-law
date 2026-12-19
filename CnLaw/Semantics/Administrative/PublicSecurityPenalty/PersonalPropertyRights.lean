import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第47至60条 · 侵犯人身权利、财产权利行为处罚档次

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
在审专题第1至11、24条、第12至23、25条、第26、
28至35条与第36至46条、既有登记第27条、传唤询问
专题（第96条起）与条号转致专题不触碰。

本专题只核第三章第三节第47至60条：第47条恐怖
残忍表演、强迫劳动与限制人身自由等；第48条组织
胁迫未成年人有偿陪侍；第49条乞讨；第50条威胁、
侮辱诽谤、诬告、报复证人、滋扰与隐私及禁止接触；
第51条殴打伤害；第52条猥亵与裸露；第53条虐待
遗弃；第54条强迫交易；第55条民族仇恨歧视；
第56条个人信息；第57条邮件快件；第58条盗窃
诈骗等；第59条损毁财物；第60条学生欺凌与学校
报告处置。第61条起妨害社会管理与程序章不在本
专题内。

第47、50、51、53条引文止于镜像规范层所载冒号，
列举行为据镜像条件字段逐项独立入参、不编造镜像
外文字，在范围说明中写明。并列行为、并列主体、
并列处置逐项独立入参；合取与析取为强克莱尼语义，
任一析取分支确立时析取即确立，未定只在可能影响
结果时传播、不塌陷为否定、也不污染无关结论。
拘留以日计、罚款以分计（整数分）；「五日以下」等
条文未明示下限者下限以零计。情节档位未定时处罚
档位未定、数值字段为零，不编码为无处罚；警告或者
罚款、拘留或者警告、拘留或者罚款、可以并处罚款、
并处罚款分别入档，未设该处置的档位记为否定。
「可以责令」以资格确立入档、非必然处置；第60条
未设处罚档次，附随处置入档、数值字段为零不表示
无处罚，见各模型范围说明。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.PersonalPropertyRights
open CnLaw CnLaw.Organization

/-- 处罚档位结论：状态、拘留日数区间、罚款分区间、警告替代、罚款替代、可以并处罚款、并处罚款与两项附随处置触发状态；状态未确立时数值字段为零。 -/
@[legal_model] structure PenaltyOutcome where
  status : FactStatus
  detentionMinDays : Nat
  detentionMaxDays : Nat
  fineMinFen : Nat
  fineMaxFen : Nat
  warningAlternative : FactStatus
  fineAlternative : FactStatus
  optionalFine : FactStatus
  mandatoryFine : FactStatus
  firstAncillary : FactStatus
  secondAncillary : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "单档处罚门控：行为确立时取该档，行为未定时结论未定，行为否定时结论否定"]
def singleOutcome (act : FactStatus) (tier undeterminedTier : PenaltyOutcome) : PenaltyOutcome :=
  match act with
  | .established => tier
  | .undetermined => undeterminedTier
  | .negated => ⟨.negated, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩

@[legal_auxiliary "两档处罚门控：行为与情节档位均确立或否定时取相应档，任一未定且可能影响档位时结论未定，行为否定时结论否定"]
def tierOutcome (act severity : FactStatus) (baseTier altTier undeterminedTier : PenaltyOutcome) : PenaltyOutcome :=
  match act, severity with
  | .established, .established => altTier
  | .established, .negated => baseTier
  | .established, .undetermined => undeterminedTier
  | .undetermined, _ => undeterminedTier
  | .negated, _ => ⟨.negated, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩

@[legal_auxiliary "单档处罚确证条件，供各条刻画证明"]
theorem singleOutcome_status_established_iff (act : FactStatus) (tier undeterminedTier : PenaltyOutcome)
    (htier : tier.status = .established) (hundet : undeterminedTier.status = .undetermined) :
    (singleOutcome act tier undeterminedTier).status = .established ↔ act = .established := by
  cases act <;> simp [singleOutcome, htier, hundet]

@[legal_auxiliary "两档处罚确证条件，供各条刻画证明"]
theorem tierOutcome_status_established_iff (act severity : FactStatus)
    (baseTier altTier undeterminedTier : PenaltyOutcome)
    (hbase : baseTier.status = .established) (halt : altTier.status = .established)
    (hundet : undeterminedTier.status = .undetermined) :
    (tierOutcome act severity baseTier altTier undeterminedTier).status = .established ↔
      act = .established ∧ (severity = .established ∨ severity = .negated) := by
  cases act <;> cases severity <;> simp [tierOutcome, hbase, halt, hundet]


@[legal_model] def article47 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 47, "1"⟩, "有下列行为之一的，处十日以上十五日以下拘留，并处一千元以上二千元以下罚款；情节较轻的，处五日以上十日以下拘留，并处一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "组织、胁迫、诱骗不满十六周岁的人或者残疾人进行恐怖、残忍表演，以暴力、威胁或者其他手段强迫他人劳动，或者非法限制他人人身自由、非法侵入他人住宅、非法搜查他人身体三类行为之一的，处十日以上十五日以下拘留，并处一千元以上二千元以下罚款；情节较轻的，处五日以上十日以下拘留，并处一千元以下罚款。"
     scopeNote := "只核第47条两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参，第一类行为的组织、胁迫、诱骗与不满十六周岁、残疾人主体及恐怖残忍表演分别入参，第二类暴力、威胁、其他手段与强迫劳动分别入参；两档均并处罚款，基础档罚款有一千元下限，情节较轻未定时档位未定。"
     externalFacts := ["是否组织不满十六周岁的人或者残疾人进行恐怖、残忍表演", "是否胁迫不满十六周岁的人或者残疾人进行恐怖、残忍表演", "是否诱骗不满十六周岁的人或者残疾人进行恐怖、残忍表演", "被组织、胁迫、诱骗者是否不满十六周岁", "被组织、胁迫、诱骗者是否为残疾人", "是否进行恐怖、残忍表演", "是否以暴力手段强迫他人劳动", "是否以威胁手段强迫他人劳动", "是否以其他手段强迫他人劳动", "是否强迫他人劳动", "是否非法限制他人人身自由", "是否非法侵入他人住宅", "是否非法搜查他人身体", "情节是否较轻"] },
   fun organize coerce induce underSixteen disabled terrorPerformance violence threat otherMeans forcedLabor restrictFreedom invadeResidence searchBody minor => tierOutcome (((((((organize.or coerce).or induce).and (underSixteen.or disabled)).and terrorPerformance).or (((violence.or threat).or otherMeans).and forcedLabor)).or ((restrictFreedom.or invadeResidence).or searchBody))) (minor) ⟨.established, 10, 15, 100000, 200000, .negated, .negated, .negated, .established, .negated, .negated⟩ ⟨.established, 5, 10, 0, 100000, .negated, .negated, .negated, .established, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article47_established :
    article47.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .negated = ⟨.established, 10, 15, 100000, 200000, .negated, .negated, .negated, .established, .negated, .negated⟩ ∧
    article47.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .negated, .established, .negated, .negated⟩ := by
  decide

theorem article47_gates :
    (article47.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article47.expected .established .established .established .established .established .established .established .established .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article47.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article47_characterization (organize : FactStatus) (coerce : FactStatus) (induce : FactStatus) (underSixteen : FactStatus) (disabled : FactStatus) (terrorPerformance : FactStatus) (violence : FactStatus) (threat : FactStatus) (otherMeans : FactStatus) (forcedLabor : FactStatus) (restrictFreedom : FactStatus) (invadeResidence : FactStatus) (searchBody : FactStatus) (minor : FactStatus) :
    ((article47.expected organize coerce induce underSixteen disabled terrorPerformance violence threat otherMeans forcedLabor restrictFreedom invadeResidence searchBody minor).status = .established ↔
      (((((((organize.or coerce).or induce).and (underSixteen.or disabled)).and terrorPerformance).or (((violence.or threat).or otherMeans).and forcedLabor)).or ((restrictFreedom.or invadeResidence).or searchBody))) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article48 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 48, "1"⟩, "组织、胁迫未成年人在不适宜未成年人活动的经营场所从事陪酒、陪唱等有偿陪侍活动的，处十日以上十五日以下拘留，并处五千元以下罚款；情节较轻的，处五日以下拘留或者五千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "组织、胁迫未成年人在不适宜未成年人活动的经营场所从事陪酒、陪唱等有偿陪侍活动的，处十日以上十五日以下拘留，并处五千元以下罚款；情节较轻的，处五日以下拘留或者五千元以下罚款。"
     scopeNote := "只核第48条两档；组织与胁迫逐项独立入参，未成年人主体、不适宜未成年人活动的经营场所与陪酒陪唱等有偿陪侍活动须同时确立，等字范围以有偿陪侍外部事实涵盖；基础档并处罚款，轻档拘留或者罚款替代，情节较轻未定时档位未定，五日以下下限以零日计。"
     externalFacts := ["是否组织未成年人在不适宜未成年人活动的经营场所从事有偿陪侍活动", "是否胁迫未成年人在不适宜未成年人活动的经营场所从事有偿陪侍活动", "被组织、胁迫者是否为未成年人", "是否在不适宜未成年人活动的经营场所", "是否从事陪酒、陪唱等有偿陪侍活动", "情节是否较轻"] },
   fun organize coerce minorSubject unsuitableVenue paidCompanionship minor => tierOutcome ((((organize.or coerce).and minorSubject).and unsuitableVenue).and paidCompanionship) (minor) ⟨.established, 10, 15, 0, 500000, .negated, .negated, .negated, .established, .negated, .negated⟩ ⟨.established, 0, 5, 0, 500000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article48_established :
    article48.expected .established .established .established .established .established .negated = ⟨.established, 10, 15, 0, 500000, .negated, .negated, .negated, .established, .negated, .negated⟩ ∧
    article48.expected .established .established .established .established .established .established = ⟨.established, 0, 5, 0, 500000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article48_gates :
    (article48.expected .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article48.expected .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article48.expected .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article48_characterization (organize : FactStatus) (coerce : FactStatus) (minorSubject : FactStatus) (unsuitableVenue : FactStatus) (paidCompanionship : FactStatus) (minor : FactStatus) :
    ((article48.expected organize coerce minorSubject unsuitableVenue paidCompanionship minor).status = .established ↔
      ((((organize.or coerce).and minorSubject).and unsuitableVenue).and paidCompanionship) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article49Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 49, "1"⟩, "胁迫、诱骗或者利用他人乞讨的，处十日以上十五日以下拘留，可以并处二千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "胁迫、诱骗或者利用他人乞讨的，处十日以上十五日以下拘留，可以并处二千元以下罚款。"
     scopeNote := "只核第49条第1款一档；胁迫、诱骗、利用逐项独立入参、任一确立即可；可以并处罚款入档。"
     externalFacts := ["是否胁迫他人乞讨", "是否诱骗他人乞讨", "是否利用他人乞讨"] },
   fun coerce induce useOther => singleOutcome (((coerce.or induce).or useOther)) ⟨.established, 10, 15, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article49Paragraph1_established :
    article49Paragraph1.expected .established .established .established = ⟨.established, 10, 15, 0, 200000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article49Paragraph1_gates :
    (article49Paragraph1.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article49Paragraph1.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article49Paragraph1.expected .negated .negated .negated).status = .negated := by
  decide

theorem article49Paragraph1_characterization (coerce : FactStatus) (induce : FactStatus) (useOther : FactStatus) :
    ((article49Paragraph1.expected coerce induce useOther).status = .established ↔
      (((coerce.or induce).or useOther)) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article49Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 49, "2"⟩, "反复纠缠、强行讨要或者以其他滋扰他人的方式乞讨的，处五日以下拘留或者警告。"⟩
     methods := [.literal]
     conclusion := "反复纠缠、强行讨要或者以其他滋扰他人的方式乞讨的，处五日以下拘留或者警告。"
     scopeNote := "只核第49条第2款一档；反复纠缠、强行讨要、其他滋扰方式逐项独立入参、任一确立即可；拘留或者警告替代入档，五日以下下限以零日计。"
     externalFacts := ["是否反复纠缠乞讨", "是否强行讨要乞讨", "是否以其他滋扰他人的方式乞讨"] },
   fun repeatedEntanglement forcibleDemanding otherHarassment => singleOutcome (((repeatedEntanglement.or forcibleDemanding).or otherHarassment)) ⟨.established, 0, 5, 0, 0, .established, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article49Paragraph2_established :
    article49Paragraph2.expected .established .established .established = ⟨.established, 0, 5, 0, 0, .established, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article49Paragraph2_gates :
    (article49Paragraph2.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article49Paragraph2.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article49Paragraph2.expected .negated .negated .negated).status = .negated := by
  decide

theorem article49Paragraph2_characterization (repeatedEntanglement : FactStatus) (forcibleDemanding : FactStatus) (otherHarassment : FactStatus) :
    ((article49Paragraph2.expected repeatedEntanglement forcibleDemanding otherHarassment).status = .established ↔
      (((repeatedEntanglement.or forcibleDemanding).or otherHarassment)) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article50Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 50, "1"⟩, "有下列行为之一的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "写恐吓信或者以其他方法威胁他人人身安全，公然侮辱他人或者捏造事实诽谤他人，捏造事实诬告陷害他人企图使他人受到刑事追究或者受到治安管理处罚，对证人及其近亲属进行威胁、侮辱、殴打或者打击报复，多次发送淫秽、侮辱、恐吓等信息或者采取滋扰、纠缠、跟踪等方法干扰他人正常生活，或者偷窥、偷拍、窃听、散布他人隐私六类行为之一的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     scopeNote := "只核第50条第1款两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参、任一确立即可，等字范围以各行为外部事实涵盖；情节较重未定时档位未定，基础档拘留或者罚款替代、重档可以并处罚款分别入档，五日以下下限以零日计。"
     externalFacts := ["是否写恐吓信或者以其他方法威胁他人人身安全", "是否公然侮辱他人或者捏造事实诽谤他人", "是否捏造事实诬告陷害他人，企图使他人受到刑事追究或者受到治安管理处罚", "是否对证人及其近亲属进行威胁、侮辱、殴打或者打击报复", "是否多次发送淫秽、侮辱、恐吓等信息或者采取滋扰、纠缠、跟踪等方法，干扰他人正常生活", "是否偷窥、偷拍、窃听、散布他人隐私", "情节是否较重"] },
   fun threatLetter insultDefame falseAccusation witnessRetaliation harassingMessages privacyInvasion heavier => tierOutcome ((((((threatLetter.or insultDefame).or falseAccusation).or witnessRetaliation).or harassingMessages).or privacyInvasion)) (heavier) ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article50Paragraph1_established :
    article50Paragraph1.expected .established .established .established .established .established .established .negated = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ∧
    article50Paragraph1.expected .established .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article50Paragraph1.expected .negated .negated .negated .negated .negated .established .negated = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ∧
    article50Paragraph1.expected .negated .negated .negated .negated .negated .established .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article50Paragraph1_gates :
    (article50Paragraph1.expected .established .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article50Paragraph1.expected .established .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article50Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article50Paragraph1_characterization (threatLetter : FactStatus) (insultDefame : FactStatus) (falseAccusation : FactStatus) (witnessRetaliation : FactStatus) (harassingMessages : FactStatus) (privacyInvasion : FactStatus) (heavier : FactStatus) :
    ((article50Paragraph1.expected threatLetter insultDefame falseAccusation witnessRetaliation harassingMessages privacyInvasion heavier).status = .established ↔
      ((((((threatLetter.or insultDefame).or falseAccusation).or witnessRetaliation).or harassingMessages).or privacyInvasion)) = .established ∧ ((heavier) = .established ∨ (heavier) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article50Paragraph2Ban :
    LegalModel (FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 50, "2"⟩, "有前款第五项规定的滋扰、纠缠、跟踪行为的，除依照前款规定给予处罚外，经公安机关负责人批准，可以责令其一定期限内禁止接触被侵害人。"⟩
     methods := [.literal]
     conclusion := "有第50条第1款第五项规定的滋扰、纠缠、跟踪行为的，除依照前款规定给予处罚外，经公安机关负责人批准，可以责令其一定期限内禁止接触被侵害人。"
     scopeNote := "只核第50条第2款前半禁止接触资格；第一项附随结论确立表示可以责令禁止接触的资格成立、非必然责令，禁止接触期限条文只说一定期限、不设数值字段；滋扰纠缠跟踪行为与公安机关负责人批准须同时确立，前款处罚另依第50条第1款模型。"
     externalFacts := ["是否有第50条第1款第五项规定的滋扰、纠缠、跟踪行为", "是否经公安机关负责人批准"] },
   fun harassment chiefApproval => singleOutcome ((harassment.and chiefApproval)) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article50Paragraph2Ban_established :
    article50Paragraph2Ban.expected .established .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .negated⟩ := by
  decide

theorem article50Paragraph2Ban_gates :
    (article50Paragraph2Ban.expected .undetermined .undetermined).status = .undetermined ∧
    (article50Paragraph2Ban.expected .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article50Paragraph2Ban.expected .negated .negated).status = .negated := by
  decide

theorem article50Paragraph2Ban_characterization (harassment : FactStatus) (chiefApproval : FactStatus) :
    ((article50Paragraph2Ban.expected harassment chiefApproval).status = .established ↔
      ((harassment.and chiefApproval)) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article50Paragraph2Violation :
    LegalModel (FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 50, "2"⟩, "对违反禁止接触规定的，处五日以上十日以下拘留，可以并处一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "违反禁止接触规定的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     scopeNote := "只核第50条第2款后半违反禁止接触规定一档；可以并处罚款入档。"
     externalFacts := ["是否违反禁止接触规定"] },
   fun violateBan => singleOutcome (violateBan) ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article50Paragraph2Violation_established :
    article50Paragraph2Violation.expected .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article50Paragraph2Violation_gates :
    (article50Paragraph2Violation.expected .undetermined).status = .undetermined ∧
    (article50Paragraph2Violation.expected .undetermined).detentionMaxDays = 0 ∧
    (article50Paragraph2Violation.expected .negated).status = .negated := by
  decide

theorem article50Paragraph2Violation_characterization (violateBan : FactStatus) :
    ((article50Paragraph2Violation.expected violateBan).status = .established ↔
      (violateBan) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article51Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 51, "1"⟩, "殴打他人的，或者故意伤害他人身体的，处五日以上十日以下拘留，并处五百元以上一千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "殴打他人，或者故意伤害他人身体的，处五日以上十日以下拘留，并处五百元以上一千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"
     scopeNote := "只核第51条第1款两档；殴打与故意伤害逐项独立入参、任一确立即可；基础档并处罚款且罚款有五百元下限，轻档拘留或者罚款替代，情节较轻未定时档位未定，五日以下下限以零日计；第2款加重情形另行建模，两款竞合待法学复核。"
     externalFacts := ["是否殴打他人", "是否故意伤害他人身体", "情节是否较轻"] },
   fun beat injure minor => tierOutcome ((beat.or injure)) (minor) ⟨.established, 5, 10, 50000, 100000, .negated, .negated, .negated, .established, .negated, .negated⟩ ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article51Paragraph1_established :
    article51Paragraph1.expected .established .established .negated = ⟨.established, 5, 10, 50000, 100000, .negated, .negated, .negated, .established, .negated, .negated⟩ ∧
    article51Paragraph1.expected .established .established .established = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article51Paragraph1_gates :
    (article51Paragraph1.expected .established .established .undetermined).status = .undetermined ∧
    (article51Paragraph1.expected .established .established .undetermined).detentionMaxDays = 0 ∧
    (article51Paragraph1.expected .negated .negated .negated).status = .negated := by
  decide

theorem article51Paragraph1_characterization (beat : FactStatus) (injure : FactStatus) (minor : FactStatus) :
    ((article51Paragraph1.expected beat injure minor).status = .established ↔
      ((beat.or injure)) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article51Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 51, "2"⟩, "有下列情形之一的，处十日以上十五日以下拘留，并处一千元以上二千元以下罚款："⟩
     methods := [.literal]
     conclusion := "结伙殴打、伤害他人，殴打、伤害残疾人、孕妇、不满十四周岁的人或者七十周岁以上的人，或者多次殴打、伤害他人或者一次殴打、伤害多人三类情形之一的，处十日以上十五日以下拘留，并处一千元以上二千元以下罚款。"
     scopeNote := "只核第51条第2款一档；引文止于镜像规范层所载冒号，列举情形据镜像条件字段逐项独立入参、任一确立即可；并处罚款且罚款有一千元下限；与第1款轻档的竞合待法学复核。"
     externalFacts := ["是否结伙殴打、伤害他人", "是否殴打、伤害残疾人、孕妇、不满十四周岁的人或者七十周岁以上的人", "是否多次殴打、伤害他人或者一次殴打、伤害多人"] },
   fun gangBeat vulnerableVictim repeatedOrMultiple => singleOutcome (((gangBeat.or vulnerableVictim).or repeatedOrMultiple)) ⟨.established, 10, 15, 100000, 200000, .negated, .negated, .negated, .established, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article51Paragraph2_established :
    article51Paragraph2.expected .established .established .established = ⟨.established, 10, 15, 100000, 200000, .negated, .negated, .negated, .established, .negated, .negated⟩ := by
  decide

theorem article51Paragraph2_gates :
    (article51Paragraph2.expected .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article51Paragraph2.expected .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article51Paragraph2.expected .negated .negated .negated).status = .negated := by
  decide

theorem article51Paragraph2_characterization (gangBeat : FactStatus) (vulnerableVictim : FactStatus) (repeatedOrMultiple : FactStatus) :
    ((article51Paragraph2.expected gangBeat vulnerableVictim repeatedOrMultiple).status = .established ↔
      (((gangBeat.or vulnerableVictim).or repeatedOrMultiple)) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article52Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 52, "1"⟩, "猥亵他人的，处五日以上十日以下拘留；猥亵精神病人、智力残疾人、不满十四周岁的人或者有其他严重情节的，处十日以上十五日以下拘留。"⟩
     methods := [.literal]
     conclusion := "猥亵他人的，处五日以上十日以下拘留；猥亵精神病人、智力残疾人、不满十四周岁的人或者有其他严重情节的，处十日以上十五日以下拘留。"
     scopeNote := "只核第52条第1款两档拘留；猥亵行为须确立，被害人属精神病人、智力残疾人、不满十四周岁或者其他严重情节逐项独立入参、任一确立即入重档，全部否定入基础档，未定且可能影响档位时档位未定。"
     externalFacts := ["是否猥亵他人", "被猥亵者是否为精神病人", "被猥亵者是否为智力残疾人", "被猥亵者是否不满十四周岁", "是否有其他严重情节"] },
   fun molest victimMental victimIntellectual victimUnderFourteen otherSerious => tierOutcome (molest) ((((victimMental.or victimIntellectual).or victimUnderFourteen).or otherSerious)) ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article52Paragraph1_established :
    article52Paragraph1.expected .established .negated .negated .negated .negated = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article52Paragraph1.expected .established .established .established .established .established = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article52Paragraph1_gates :
    (article52Paragraph1.expected .established .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article52Paragraph1.expected .established .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article52Paragraph1.expected .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article52Paragraph1_characterization (molest : FactStatus) (victimMental : FactStatus) (victimIntellectual : FactStatus) (victimUnderFourteen : FactStatus) (otherSerious : FactStatus) :
    ((article52Paragraph1.expected molest victimMental victimIntellectual victimUnderFourteen otherSerious).status = .established ↔
      (molest) = .established ∧ (((((victimMental.or victimIntellectual).or victimUnderFourteen).or otherSerious)) = .established ∨ ((((victimMental.or victimIntellectual).or victimUnderFourteen).or otherSerious)) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article52Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 52, "2"⟩, "在公共场所故意裸露身体隐私部位的，处警告或者五百元以下罚款；情节恶劣的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "在公共场所故意裸露身体隐私部位的，处警告或者五百元以下罚款；情节恶劣的，处五日以上十日以下拘留。"
     scopeNote := "只核第52条第2款两档；公共场所与故意裸露身体隐私部位须同时确立；基础档警告或者罚款替代，情节恶劣未定时档位未定。"
     externalFacts := ["是否在公共场所", "是否故意裸露身体隐私部位", "情节是否恶劣"] },
   fun publicPlace intentionalExposure badCircumstances => tierOutcome ((publicPlace.and intentionalExposure)) (badCircumstances) ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article52Paragraph2_established :
    article52Paragraph2.expected .established .established .negated = ⟨.established, 0, 0, 0, 50000, .established, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article52Paragraph2.expected .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article52Paragraph2_gates :
    (article52Paragraph2.expected .established .established .undetermined).status = .undetermined ∧
    (article52Paragraph2.expected .established .established .undetermined).detentionMaxDays = 0 ∧
    (article52Paragraph2.expected .negated .negated .negated).status = .negated := by
  decide

theorem article52Paragraph2_characterization (publicPlace : FactStatus) (intentionalExposure : FactStatus) (badCircumstances : FactStatus) :
    ((article52Paragraph2.expected publicPlace intentionalExposure badCircumstances).status = .established ↔
      ((publicPlace.and intentionalExposure)) = .established ∧ ((badCircumstances) = .established ∨ (badCircumstances) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article53 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 53, "1"⟩, "有下列行为之一的，处五日以下拘留或者警告；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款："⟩
     methods := [.literal]
     conclusion := "虐待家庭成员、被虐待人或者其监护人要求处理，对未成年人、老年人、患病的人、残疾人等负有监护、看护职责的人虐待被监护、看护的人，或者遗弃没有独立生活能力的被扶养人三类行为之一的，处五日以下拘留或者警告；情节较重的，处五日以上十日以下拘留，可以并处一千元以下罚款。"
     scopeNote := "只核第53条两档；引文止于镜像规范层所载冒号，列举行为据镜像条件字段逐项独立入参，第一类虐待家庭成员与被虐待人或者其监护人要求处理须同时确立，等字范围以监护看护外部事实涵盖；情节较重未定时档位未定，基础档拘留或者警告替代、重档可以并处罚款分别入档，五日以下下限以零日计。"
     externalFacts := ["是否虐待家庭成员", "被虐待人或者其监护人是否要求处理", "对未成年人、老年人、患病的人、残疾人等负有监护、看护职责的人是否虐待被监护、看护的人", "是否遗弃没有独立生活能力的被扶养人", "情节是否较重"] },
   fun abuseFamily requestHandling carerAbuse abandonDependent heavier => tierOutcome ((((abuseFamily.and requestHandling).or carerAbuse).or abandonDependent)) (heavier) ⟨.established, 0, 5, 0, 0, .established, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article53_established :
    article53.expected .established .established .established .established .negated = ⟨.established, 0, 5, 0, 0, .established, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article53.expected .established .established .established .established .established = ⟨.established, 5, 10, 0, 100000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article53_gates :
    (article53.expected .established .established .established .established .undetermined).status = .undetermined ∧
    (article53.expected .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article53.expected .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article53_characterization (abuseFamily : FactStatus) (requestHandling : FactStatus) (carerAbuse : FactStatus) (abandonDependent : FactStatus) (heavier : FactStatus) :
    ((article53.expected abuseFamily requestHandling carerAbuse abandonDependent heavier).status = .established ↔
      ((((abuseFamily.and requestHandling).or carerAbuse).or abandonDependent)) = .established ∧ ((heavier) = .established ∨ (heavier) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article54 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 54, "1"⟩, "强买强卖商品，强迫他人提供服务或者强迫他人接受服务的，处五日以上十日以下拘留，并处三千元以上五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "强买强卖商品，强迫他人提供服务或者强迫他人接受服务的，处五日以上十日以下拘留，并处三千元以上五千元以下罚款；情节较轻的，处五日以下拘留或者一千元以下罚款。"
     scopeNote := "只核第54条两档；三类行为逐项独立入参、任一确立即可；基础档并处罚款且罚款有三千元下限，轻档拘留或者罚款替代，情节较轻未定时档位未定，五日以下下限以零日计。"
     externalFacts := ["是否强买强卖商品", "是否强迫他人提供服务", "是否强迫他人接受服务", "情节是否较轻"] },
   fun forcedTrade forceProvideService forceAcceptService minor => tierOutcome (((forcedTrade.or forceProvideService).or forceAcceptService)) (minor) ⟨.established, 5, 10, 300000, 500000, .negated, .negated, .negated, .established, .negated, .negated⟩ ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article54_established :
    article54.expected .established .established .established .negated = ⟨.established, 5, 10, 300000, 500000, .negated, .negated, .negated, .established, .negated, .negated⟩ ∧
    article54.expected .established .established .established .established = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article54_gates :
    (article54.expected .established .established .established .undetermined).status = .undetermined ∧
    (article54.expected .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article54.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article54_characterization (forcedTrade : FactStatus) (forceProvideService : FactStatus) (forceAcceptService : FactStatus) (minor : FactStatus) :
    ((article54.expected forcedTrade forceProvideService forceAcceptService minor).status = .established ↔
      (((forcedTrade.or forceProvideService).or forceAcceptService)) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article55 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 55, "1"⟩, "煽动民族仇恨、民族歧视，或者在出版物、信息网络中刊载民族歧视、侮辱内容的，处十日以上十五日以下拘留，可以并处三千元以下罚款；情节较轻的，处五日以下拘留或者三千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "煽动民族仇恨、民族歧视，或者在出版物、信息网络中刊载民族歧视、侮辱内容的，处十日以上十五日以下拘留，可以并处三千元以下罚款；情节较轻的，处五日以下拘留或者三千元以下罚款。"
     scopeNote := "只核第55条两档；煽动民族仇恨、煽动民族歧视与出版物、信息网络刊载逐项独立入参、任一确立即可；基础档可以并处罚款，轻档拘留或者罚款替代，情节较轻未定时档位未定，五日以下下限以零日计。"
     externalFacts := ["是否煽动民族仇恨", "是否煽动民族歧视", "是否在出版物中刊载民族歧视、侮辱内容", "是否在信息网络中刊载民族歧视、侮辱内容", "情节是否较轻"] },
   fun inciteHatred inciteDiscrimination publicationContent networkContent minor => tierOutcome ((((inciteHatred.or inciteDiscrimination).or publicationContent).or networkContent)) (minor) ⟨.established, 10, 15, 0, 300000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 0, 300000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article55_established :
    article55.expected .established .established .established .established .negated = ⟨.established, 10, 15, 0, 300000, .negated, .negated, .established, .negated, .negated, .negated⟩ ∧
    article55.expected .established .established .established .established .established = ⟨.established, 0, 5, 0, 300000, .negated, .established, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article55_gates :
    (article55.expected .established .established .established .established .undetermined).status = .undetermined ∧
    (article55.expected .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article55.expected .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article55_characterization (inciteHatred : FactStatus) (inciteDiscrimination : FactStatus) (publicationContent : FactStatus) (networkContent : FactStatus) (minor : FactStatus) :
    ((article55.expected inciteHatred inciteDiscrimination publicationContent networkContent minor).status = .established ↔
      ((((inciteHatred.or inciteDiscrimination).or publicationContent).or networkContent)) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article56Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 56, "1"⟩, "违反国家有关规定，向他人出售或者提供个人信息的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留。"⟩
     methods := [.literal]
     conclusion := "违反国家有关规定，向他人出售或者提供个人信息的，处十日以上十五日以下拘留；情节较轻的，处五日以下拘留。"
     scopeNote := "只核第56条第1款两档拘留；违反国家有关规定须与出售、提供之一同时确立，出售与提供逐项独立入参；情节较轻未定时档位未定，五日以下下限以零日计。"
     externalFacts := ["是否违反国家有关规定", "是否向他人出售个人信息", "是否向他人提供个人信息", "情节是否较轻"] },
   fun violateStateRules sellInfo provideInfo minor => tierOutcome ((violateStateRules.and (sellInfo.or provideInfo))) (minor) ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article56Paragraph1_established :
    article56Paragraph1.expected .established .established .established .negated = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article56Paragraph1.expected .established .established .established .established = ⟨.established, 0, 5, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article56Paragraph1_gates :
    (article56Paragraph1.expected .established .established .established .undetermined).status = .undetermined ∧
    (article56Paragraph1.expected .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article56Paragraph1.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article56Paragraph1_characterization (violateStateRules : FactStatus) (sellInfo : FactStatus) (provideInfo : FactStatus) (minor : FactStatus) :
    ((article56Paragraph1.expected violateStateRules sellInfo provideInfo minor).status = .established ↔
      ((violateStateRules.and (sellInfo.or provideInfo))) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article56Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 56, "2"⟩, "窃取或者以其他方法非法获取个人信息的，依照前款的规定处罚。"⟩
     methods := [.literal]
     conclusion := "窃取或者以其他方法非法获取个人信息的，依照第56条第1款的规定处罚：处十日以上十五日以下拘留；情节较轻的，处五日以下拘留。"
     scopeNote := "只核第56条第2款转致第1款两档拘留；窃取与以其他方法非法获取逐项独立入参、任一确立即可；情节较轻未定时档位未定，五日以下下限以零日计。"
     externalFacts := ["是否窃取个人信息", "是否以其他方法非法获取个人信息", "情节是否较轻"] },
   fun stealInfo otherIllegalObtain minor => tierOutcome ((stealInfo.or otherIllegalObtain)) (minor) ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 0, 5, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article56Paragraph2_established :
    article56Paragraph2.expected .established .established .negated = ⟨.established, 10, 15, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article56Paragraph2.expected .established .established .established = ⟨.established, 0, 5, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article56Paragraph2_gates :
    (article56Paragraph2.expected .established .established .undetermined).status = .undetermined ∧
    (article56Paragraph2.expected .established .established .undetermined).detentionMaxDays = 0 ∧
    (article56Paragraph2.expected .negated .negated .negated).status = .negated := by
  decide

theorem article56Paragraph2_characterization (stealInfo : FactStatus) (otherIllegalObtain : FactStatus) (minor : FactStatus) :
    ((article56Paragraph2.expected stealInfo otherIllegalObtain minor).status = .established ↔
      ((stealInfo.or otherIllegalObtain)) = .established ∧ ((minor) = .established ∨ (minor) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article57 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 57, "1"⟩, "冒领、隐匿、毁弃、倒卖、私自开拆或者非法检查他人邮件、快件的，处警告或者一千元以下罚款；情节较重的，处五日以上十日以下拘留。"⟩
     methods := [.literal]
     conclusion := "冒领、隐匿、毁弃、倒卖、私自开拆或者非法检查他人邮件、快件的，处警告或者一千元以下罚款；情节较重的，处五日以上十日以下拘留。"
     scopeNote := "只核第57条两档；六类行为逐项独立入参、任一确立即可；基础档警告或者罚款替代，情节较重未定时档位未定。"
     externalFacts := ["是否冒领他人邮件、快件", "是否隐匿他人邮件、快件", "是否毁弃他人邮件、快件", "是否倒卖他人邮件、快件", "是否私自开拆他人邮件、快件", "是否非法检查他人邮件、快件", "情节是否较重"] },
   fun falseClaim conceal destroy resell openWithoutAuthority illegalInspect heavier => tierOutcome ((((((falseClaim.or conceal).or destroy).or resell).or openWithoutAuthority).or illegalInspect)) (heavier) ⟨.established, 0, 0, 0, 100000, .established, .negated, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article57_established :
    article57.expected .established .established .established .established .established .established .negated = ⟨.established, 0, 0, 0, 100000, .established, .negated, .negated, .negated, .negated, .negated⟩ ∧
    article57.expected .established .established .established .established .established .established .established = ⟨.established, 5, 10, 0, 0, .negated, .negated, .negated, .negated, .negated, .negated⟩ := by
  decide

theorem article57_gates :
    (article57.expected .established .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article57.expected .established .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article57.expected .negated .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article57_characterization (falseClaim : FactStatus) (conceal : FactStatus) (destroy : FactStatus) (resell : FactStatus) (openWithoutAuthority : FactStatus) (illegalInspect : FactStatus) (heavier : FactStatus) :
    ((article57.expected falseClaim conceal destroy resell openWithoutAuthority illegalInspect heavier).status = .established ↔
      ((((((falseClaim.or conceal).or destroy).or resell).or openWithoutAuthority).or illegalInspect)) = .established ∧ ((heavier) = .established ∨ (heavier) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article58 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 58, "1"⟩, "盗窃、诈骗、哄抢、抢夺或者敲诈勒索的，处五日以上十日以下拘留或者二千元以下罚款；情节较重的，处十日以上十五日以下拘留，可以并处三千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "盗窃、诈骗、哄抢、抢夺或者敲诈勒索的，处五日以上十日以下拘留或者二千元以下罚款；情节较重的，处十日以上十五日以下拘留，可以并处三千元以下罚款。"
     scopeNote := "只核第58条两档；五类行为逐项独立入参、任一确立即可；基础档拘留或者罚款替代，重档可以并处罚款，情节较重未定时档位未定。"
     externalFacts := ["是否盗窃", "是否诈骗", "是否哄抢", "是否抢夺", "是否敲诈勒索", "情节是否较重"] },
   fun theft fraud mobSeizure snatch extortion heavier => tierOutcome (((((theft.or fraud).or mobSeizure).or snatch).or extortion)) (heavier) ⟨.established, 5, 10, 0, 200000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.established, 10, 15, 0, 300000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article58_established :
    article58.expected .established .established .established .established .established .negated = ⟨.established, 5, 10, 0, 200000, .negated, .established, .negated, .negated, .negated, .negated⟩ ∧
    article58.expected .established .established .established .established .established .established = ⟨.established, 10, 15, 0, 300000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article58_gates :
    (article58.expected .established .established .established .established .established .undetermined).status = .undetermined ∧
    (article58.expected .established .established .established .established .established .undetermined).detentionMaxDays = 0 ∧
    (article58.expected .negated .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article58_characterization (theft : FactStatus) (fraud : FactStatus) (mobSeizure : FactStatus) (snatch : FactStatus) (extortion : FactStatus) (heavier : FactStatus) :
    ((article58.expected theft fraud mobSeizure snatch extortion heavier).status = .established ↔
      (((((theft.or fraud).or mobSeizure).or snatch).or extortion)) = .established ∧ ((heavier) = .established ∨ (heavier) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article59 :
    LegalModel (FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 59, "1"⟩, "故意损毁公私财物的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处三千元以下罚款。"⟩
     methods := [.literal]
     conclusion := "故意损毁公私财物的，处五日以下拘留或者一千元以下罚款；情节较重的，处五日以上十日以下拘留，可以并处三千元以下罚款。"
     scopeNote := "只核第59条两档；基础档拘留或者罚款替代，重档可以并处罚款，情节较重未定时档位未定，五日以下下限以零日计。"
     externalFacts := ["是否故意损毁公私财物", "情节是否较重"] },
   fun damageProperty heavier => tierOutcome (damageProperty) (heavier) ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ⟨.established, 5, 10, 0, 300000, .negated, .negated, .established, .negated, .negated, .negated⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article59_established :
    article59.expected .established .negated = ⟨.established, 0, 5, 0, 100000, .negated, .established, .negated, .negated, .negated, .negated⟩ ∧
    article59.expected .established .established = ⟨.established, 5, 10, 0, 300000, .negated, .negated, .established, .negated, .negated, .negated⟩ := by
  decide

theorem article59_gates :
    (article59.expected .established .undetermined).status = .undetermined ∧
    (article59.expected .established .undetermined).detentionMaxDays = 0 ∧
    (article59.expected .negated .negated).status = .negated := by
  decide

theorem article59_characterization (damageProperty : FactStatus) (heavier : FactStatus) :
    ((article59.expected damageProperty heavier).status = .established ↔
      (damageProperty) = .established ∧ ((heavier) = .established ∨ (heavier) = .negated)) := by
  exact tierOutcome_status_established_iff _ _ _ _ _ rfl rfl rfl

@[legal_model] def article60Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 60, "1"⟩, "以殴打、侮辱、恐吓等方式实施学生欺凌，违反治安管理的，公安机关应当依照本法、《中华人民共和国预防未成年人犯罪法》的规定，给予治安管理处罚、采取相应矫治教育等措施。"⟩
     methods := [.literal]
     conclusion := "以殴打、侮辱、恐吓等方式实施学生欺凌，违反治安管理的，公安机关应当依照本法、《中华人民共和国预防未成年人犯罪法》的规定，给予治安管理处罚、采取相应矫治教育等措施。"
     scopeNote := "只核第60条第1款处置触发；殴打、侮辱、恐吓、其他方式逐项独立入参、任一确立即可，等字范围以其他方式外部事实涵盖，违反治安管理须同时确立；第一项附随结论为给予治安管理处罚、第二项为采取相应矫治教育等措施，本条未设处罚档次、具体档次依本法其他条文，数值字段为零不表示无处罚。"
     externalFacts := ["是否以殴打方式实施学生欺凌", "是否以侮辱方式实施学生欺凌", "是否以恐吓方式实施学生欺凌", "是否以其他方式实施学生欺凌", "是否违反治安管理"] },
   fun beatBullying insultBullying intimidateBullying otherBullying violatesPublicSecurity => singleOutcome (((((beatBullying.or insultBullying).or intimidateBullying).or otherBullying).and violatesPublicSecurity)) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .established⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article60Paragraph1_established :
    article60Paragraph1.expected .established .established .established .established .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .established⟩ := by
  decide

theorem article60Paragraph1_gates :
    (article60Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article60Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article60Paragraph1.expected .negated .negated .negated .negated .negated).status = .negated := by
  decide

theorem article60Paragraph1_characterization (beatBullying : FactStatus) (insultBullying : FactStatus) (intimidateBullying : FactStatus) (otherBullying : FactStatus) (violatesPublicSecurity : FactStatus) :
    ((article60Paragraph1.expected beatBullying insultBullying intimidateBullying otherBullying violatesPublicSecurity).status = .established ↔
      (((((beatBullying.or insultBullying).or intimidateBullying).or otherBullying).and violatesPublicSecurity)) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

@[legal_model] def article60Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → PenaltyOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 60, "2"⟩, "学校违反有关法律法规规定，明知发生严重的学生欺凌或者明知发生其他侵害未成年学生的犯罪，不按规定报告或者处置的，责令改正，对其直接负责的主管人员和其他直接责任人员，建议有关部门依法予以处分。"⟩
     methods := [.literal]
     conclusion := "学校违反有关法律法规规定，明知发生严重的学生欺凌或者明知发生其他侵害未成年学生的犯罪，不按规定报告或者处置的，责令改正，对其直接负责的主管人员和其他直接责任人员，建议有关部门依法予以处分。"
     scopeNote := "只核第60条第2款处置触发；学校违反有关法律法规规定、明知严重学生欺凌或者其他侵害未成年学生犯罪、不按规定报告或者处置须同时确立，明知两类情形逐项独立入参；第一项附随结论为责令改正、第二项为建议有关部门对直接负责的主管人员和其他直接责任人员依法予以处分，本条未设罚款拘留档次、数值字段为零不表示无处置。"
     externalFacts := ["学校是否违反有关法律法规规定", "学校是否明知发生严重的学生欺凌", "学校是否明知发生其他侵害未成年学生的犯罪", "学校是否不按规定报告或者处置"] },
   fun schoolViolatesRules knowsSeriousBullying knowsOtherCrime failsReportOrHandle => singleOutcome (((schoolViolatesRules.and (knowsSeriousBullying.or knowsOtherCrime)).and failsReportOrHandle)) ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .established⟩ ⟨.undetermined, 0, 0, 0, 0, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined, .undetermined⟩⟩

theorem article60Paragraph2_established :
    article60Paragraph2.expected .established .established .established .established = ⟨.established, 0, 0, 0, 0, .negated, .negated, .negated, .negated, .established, .established⟩ := by
  decide

theorem article60Paragraph2_gates :
    (article60Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).status = .undetermined ∧
    (article60Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).detentionMaxDays = 0 ∧
    (article60Paragraph2.expected .negated .negated .negated .negated).status = .negated := by
  decide

theorem article60Paragraph2_characterization (schoolViolatesRules : FactStatus) (knowsSeriousBullying : FactStatus) (knowsOtherCrime : FactStatus) (failsReportOrHandle : FactStatus) :
    ((article60Paragraph2.expected schoolViolatesRules knowsSeriousBullying knowsOtherCrime failsReportOrHandle).status = .established ↔
      (((schoolViolatesRules.and (knowsSeriousBullying.or knowsOtherCrime)).and failsReportOrHandle)) = .established) := by
  exact singleOutcome_status_established_iff _ _ _ rfl rfl

theorem article47_mandatory_fine_floor_only_in_base_tier :
    (article47.expected .established .negated .negated .established .negated .established .negated .negated .negated .negated .negated .negated .negated .negated).fineMinFen = 100000 ∧
    (article47.expected .established .negated .negated .established .negated .established .negated .negated .negated .negated .negated .negated .negated .established).fineMinFen = 0 ∧
    (article47.expected .negated .negated .negated .negated .negated .negated .established .negated .negated .established .negated .negated .negated .negated).status = .established := by
  decide

theorem article50_ban_requires_approval :
    (article50Paragraph2Ban.expected .established .negated).status = .negated ∧
    (article50Paragraph2Ban.expected .established .undetermined).status = .undetermined ∧
    (article50Paragraph2Ban.expected .undetermined .established).status = .undetermined := by
  decide

theorem article52_victim_category_gate :
    (article52Paragraph1.expected .established .negated .negated .negated .negated).detentionMaxDays = 10 ∧
    (article52Paragraph1.expected .established .negated .negated .established .negated).detentionMinDays = 10 ∧
    (article52Paragraph1.expected .negated .established .established .established .established).status = .negated := by
  decide

theorem article53_request_gate :
    (article53.expected .established .negated .negated .negated .negated).status = .negated ∧
    (article53.expected .established .undetermined .negated .negated .negated).status = .undetermined ∧
    (article53.expected .negated .negated .established .negated .negated).status = .established := by
  decide

theorem article56_sale_or_provide_independent :
    (article56Paragraph1.expected .established .established .negated .negated).status = .established ∧
    (article56Paragraph1.expected .negated .established .established .negated).status = .negated ∧
    (article56Paragraph2.expected .negated .established .established).detentionMaxDays = 5 := by
  decide

theorem article60_dispositions_without_tier :
    (article60Paragraph1.expected .established .negated .negated .negated .established).firstAncillary = .established ∧
    (article60Paragraph1.expected .established .negated .negated .negated .established).secondAncillary = .established ∧
    (article60Paragraph1.expected .established .negated .negated .negated .established).detentionMaxDays = 0 ∧
    (article60Paragraph2.expected .established .negated .established .established).firstAncillary = .established ∧
    (article60Paragraph2.expected .established .negated .negated .established).status = .negated := by
  decide

end CnLaw.Semantics.Administrative.PublicSecurityPenalty.PersonalPropertyRights
