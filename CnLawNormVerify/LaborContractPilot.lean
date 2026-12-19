import CnLawNormVerify.Adapter
import CnLaw.Semantics.Social.LaborContract.FirstHireDoubleWage

/-! 劳动合同法试点首批（第82条二倍工资）的 Norm–Semantics 精确对照。
只核对固定原文、已登记快照与模型引文的字面一致性及所列字段；
不判断规范是否完整、不确认证明体已覆盖全部法律解释。 -/
namespace CnLawNormVerify.LaborContractPilot

open CnLaw CnLawNormVerify CnLaw.Semantics.FirstHireDoubleWage

private def locate (article : Nat) (paragraph : String) : LawSource.Provision :=
  ⟨.registered "cn_06_018", "2012-12-28", ArticleId.ordinary article, paragraph⟩

-- 主引文不能随模型改换款号。两条辅助引文按完整端点唯一取回。
private def firstHireSources (model : LegalModel (Facts → Option Assessment)) :
    List (Option LawSource.SourceText) :=
  [ if model.provision == locate 82 "1" then some model.reading.source else none,
    model.supportingSource? (locate 10 "2"),
    model.supportingSource? (locate 14 "3") ]

example :
    let reading := firstHireRule.reading
    let other := { reading.source with provision := locate 82 "2" }
    let swapped := { firstHireRule with reading := { reading with source := other } }
    (firstHireSources swapped).map Option.isSome = [false, true, true] := by decide

example :
    let reading := firstHireRule.reading
    let repeated := { reading with supporting := reading.supporting ++ reading.supporting }
    (firstHireSources { firstHireRule with reading := repeated }).map Option.isSome =
      [true, false, false] := by decide

/-- 主法第82条第1款、第10条第2款、第14条第3款：快照逐字匹配模型所绑引文，
并精确核对全国 Norm 抽取的所列字段。第82条第2款、第97条第2款单列于证据表，
本函数不作模型覆盖声明。 -/
def firstHireChecks (snapshot : Snapshot) : List Bool :=
  let quotations := (firstHireSources firstHireRule).map fun
    | some s => quotationRegressions s snapshot == [true]
    | none => false
  let art82p1 : Norm :=
    ⟨.penalty, "用人单位",
     "自用工之日起超过一个月不满一年未与劳动者订立书面劳动合同的，应当向劳动者每月支付二倍的工资",
     ["自用工之日起超过一个月不满一年未与劳动者订立书面劳动合同"], [],
     "自用工之日起超过一个月不满一年", "二倍的工资", "", [],
     "用人单位自用工之日起超过一个月不满一年未与劳动者订立书面劳动合同的，应当向劳动者每月支付二倍的工资。"⟩
  let art10p2 : Norm :=
    ⟨.duty, "用人单位", "订立书面劳动合同",
     ["已建立劳动关系，未同时订立书面劳动合同"], [], "自用工之日起一个月内", "一个月", "", [],
     "已建立劳动关系，未同时订立书面劳动合同的，应当自用工之日起一个月内订立书面劳动合同。"⟩
  let art14p3 : Norm :=
    ⟨.effect, "用人单位与劳动者", "视为已订立无固定期限劳动合同",
     ["用人单位自用工之日起满一年不与劳动者订立书面劳动合同"], [], "自用工之日起满一年", "", "", [],
     "用人单位自用工之日起满一年不与劳动者订立书面劳动合同的，视为用人单位与劳动者已订立无固定期限劳动合同。"⟩
  quotations ++
  [ lookup (locate 82 "1") snapshot == .found [art82p1],
    lookup (locate 10 "2") snapshot == .found [art10p2],
    lookup (locate 14 "3") snapshot == .found [art14p3],
    (lookup (locate 82 "1") { snapshot with edition := "2007-06-29" }) == .unavailableEdition ]

end CnLawNormVerify.LaborContractPilot
