-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.System

/- Synthetic corollaries. Input facts are explicit and change one at a time.
   The project budget is in yuan. All bids are admitted single-brand goods. -/
namespace RuleGauge.Walkthrough
open RuleGauge.System

def project : Project where
  scope := ⟨true,.authority,true,⟨1500000,0,0,false⟩,.general,1000000,false,false,false,false⟩
  construction := ⟨.goods,false,false,false,false⟩
  dateYMD := 20260601
  specialProcedure := false
  standardised := false
  fixedPrice := false
  budgetYuan := 1500000
  technicalComplexity := false
  socialImpact := false
  members := [⟨1,false,true,false,false,none⟩, ⟨2,true,false,false,true,none⟩,
    ⟨3,true,false,false,true,none⟩, ⟨4,true,false,false,true,none⟩,
    ⟨5,true,false,false,true,none⟩]
  chair := 2
  issued := 0
  materialNotice := some 5
  supplyDays := 5
  closing := 20
  allWritten := true
  review := ⟨false,true,true,false,false,false,false,true,false,false,true,
    false,false,false,false,false⟩
  file := {
    config := ⟨true,50,10,1⟩
    rules := { budget := 1500000, limit := 0 }
    bids := [ { bid := ⟨1,1,1000000,50,false⟩ }, { bid := ⟨2,2,1100000,40,false⟩ },
              { bid := ⟨3,3,1200000,30,false⟩ } ]
  }

def trial (p : Project) := decideAward p 1 false false false

theorem passesAllModeledGates : trial project = .outcome (.selected 1) := by decide +kernel

theorem delayedOneDay :
    trial {project with materialNotice := some 6} = .halted .insufficientTime ∧
    trial {project with materialNotice := some 6, closing := 21} = .outcome (.selected 1) := by
  decide +kernel

theorem unchangedButUnreported :
    let x := {project.review with reReviewed := true, exceptionGranted := true}
    trial {project with review := x} = .halted .checkReview ∧
    trial {project with review := {x with writtenReport := true}} = .outcome (.selected 1) := by
  decide +kernel

theorem wrongDomain :
    trial {project with construction := ⟨.goods,true,true,true,false⟩} = .halted .otherLaw ∧
    trial {project with standardised := true} = .halted .otherMethod ∧
    trial {project with fixedPrice := true} = .halted .otherMethod := by decide +kernel

theorem newRisk :
    trial {project with socialImpact := true} = .halted .checkPanel ∧
    trial {project with technicalComplexity := true} = .halted .checkPanel := by decide +kernel

theorem twoColumns :
    let f := {project.file with
      config := ⟨true,50,20,1⟩
      bids := [ { bid := ⟨1,1,1000000,50,false⟩ }, { bid := ⟨2,2,1100000,44,true⟩ },
                { bid := ⟨3,3,1200000,10,false⟩ } ]}
    trial {project with file := f} = .priceBasisMatters [1] [2] := by decide +kernel

theorem cannotPickFirstArrayEntry :
    let f := {project.file with
      bids := [ { bid := ⟨1,1,1000000,50,false⟩ }, { bid := ⟨2,2,1000000,50,false⟩ },
                { bid := ⟨3,3,1200000,10,false⟩ } ]}
    trial {project with file := f} = .outcome .pendingTie := by decide +kernel

end RuleGauge.Walkthrough
