-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Party.Actors
import CnLaw.Semantics.Economic.GovernmentProcurement.Party.Qualification
import CnLaw.Semantics.Economic.GovernmentProcurement.Party.Discrimination
import CnLaw.Semantics.Economic.GovernmentProcurement.Party.Joint

/-! 政府采购当事人章（GPL 14–25、GPR 11–22）总入口。
Actors：采购人、代理机构、供应商定义与委托链闸门、行为禁令。
Qualification：一般资格、重大违法记录三年窗口、证明材料、资格预审。
Discrimination：GPR 20 八项差别歧视三值清单。
Joint：联合体、同一合同参投集合独立性（GPR 18、22）。 -/
