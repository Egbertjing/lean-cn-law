-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Examples.GovernmentProcurement.RuleGauge
open RuleGauge RuleGauge.Audit
namespace RuleGauge.AuditReplay

set_option maxHeartbeats 6000000

theorem test_gate_empty : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[],[]⟩ =
    ⟨.noOpen,[],[],[],[],[],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_gate_two : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,70,20,false⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.noOpen,[],[],[],[],[],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_gate_unqualified : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,70,20,false⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,false,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.noEvaluate,[],[],[],[],[],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_gate_unqualified_before_conformity : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨5,5,40,20,false⟩,false,true,false,0⟩,⟨⟨7,7,102,20,false⟩,true,true,false,0⟩,⟨⟨2,2,45,20,false⟩,true,false,false,0⟩],[]⟩ =
    ⟨.noEvaluate,[],[],[],[],[],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_gate_nonconforming : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,70,20,false⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,true,false,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.shortPool,[],[],[],[],[],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_gate_over_budget : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,70,20,false⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,101,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.shortPool,[],[],[],[],[],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_gate_over_limit : assess
    ⟨⟨true,50,10,1⟩,⟨100,89,50,50,45,false⟩,[⟨⟨1,1,70,20,false⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.shortPool,[],[],[],[],[],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_gate_two_brands : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨5,2,65,20,false⟩,true,true,false,0⟩,⟨⟨4,1,64,20,false⟩,true,true,false,0⟩,⟨⟨1,2,61,20,false⟩,true,true,false,0⟩,⟨⟨3,2,63,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.shortPool,[],[],[],[],[],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_gate_two_brands_services : assess
    ⟨⟨false,10,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨5,2,65,20,false⟩,true,true,false,0⟩,⟨⟨4,1,64,20,false⟩,true,true,false,0⟩,⟨⟨1,2,61,20,false⟩,true,true,false,0⟩,⟨⟨3,2,63,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[5,4,1,3],[⟨5,0⟩,⟨4,0⟩,⟨1,0⟩,⟨3,0⟩],[],[],[5,4,1,3],6100,[5,4,1,3],[⟨5,4,4⟩,⟨4,3,3⟩,⟨1,1,1⟩,⟨3,2,2⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_gate_three_brands : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨5,2,65,20,false⟩,true,true,false,0⟩,⟨⟨4,1,64,20,false⟩,true,true,false,0⟩,⟨⟨1,2,61,20,false⟩,true,true,false,0⟩,⟨⟨3,2,63,20,false⟩,true,true,false,0⟩,⟨⟨10,3,90,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[5,4,1,3,10],[⟨5,0⟩,⟨4,0⟩,⟨1,0⟩,⟨3,0⟩,⟨10,0⟩],[],[],[5,4,1,3,10],6100,[4,1,10],[⟨4,2,2⟩,⟨1,1,1⟩,⟨10,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_gate_at_limit : assess
    ⟨⟨true,50,10,1⟩,⟨110,90,50,50,45,false⟩,[⟨⟨1,1,70,20,false⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩],[],[],[1,2,3],7000,[1,2,3],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_gate_skip_multiple : assess
    ⟨⟨true,50,20,1⟩,⟨120,100,50,50,45,false⟩,[⟨⟨8,8,30,20,false⟩,false,true,true,0⟩,⟨⟨5,5,70,20,false⟩,true,true,false,0⟩,⟨⟨9,9,40,20,false⟩,true,false,false,0⟩,⟨⟨17,17,100,20,false⟩,true,true,false,0⟩,⟨⟨2,2,101,20,true⟩,true,true,false,0⟩,⟨⟨3,3,80,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[5,17,3],[⟨5,0⟩,⟨17,0⟩,⟨3,0⟩],[],[],[5,17,3],7000,[5,17,3],[⟨5,1,1⟩,⟨17,3,3⟩,⟨3,2,2⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_gate_original_above_limit_even_with_discount : assess
    ⟨⟨true,50,10,1⟩,⟨120,100,50,50,45,false⟩,[⟨⟨1,1,95,20,false⟩,true,true,false,0⟩,⟨⟨2,2,100,20,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,true⟩,true,true,false,0⟩],[]⟩ =
    ⟨.shortPool,[],[],[],[],[],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_mean_below : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,60,50,45,false⟩,[⟨⟨1,1,47,20,false⟩,true,true,false,0⟩,⟨⟨2,2,72,20,false⟩,true,true,false,0⟩,⟨⟨3,3,100,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3,4],[⟨1,1⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[1],[],[2,3,4],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_second_below : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,47,20,false⟩,true,true,false,0⟩,⟨⟨2,2,96,20,false⟩,true,true,false,0⟩,⟨⟨3,3,97,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3],[⟨1,2⟩,⟨2,0⟩,⟨3,0⟩],[1],[],[2,3],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_cap_below : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,44,20,false⟩,true,true,false,0⟩,⟨⟨2,2,60,20,false⟩,true,true,false,0⟩,⟨⟨3,3,80,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3],[⟨1,4⟩,⟨2,0⟩,⟨3,0⟩],[1],[],[2,3],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_all_three_below : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,44,20,false⟩,true,true,false,0⟩,⟨⟨2,2,90,20,false⟩,true,true,false,0⟩,⟨⟨3,3,99,20,false⟩,true,true,false,0⟩,⟨⟨4,4,99,20,false⟩,true,true,false,0⟩,⟨⟨5,5,99,20,false⟩,true,true,false,0⟩,⟨⟨6,6,99,20,false⟩,true,true,false,0⟩,⟨⟨7,7,99,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3,4,5,6,7],[⟨1,7⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩,⟨6,0⟩,⟨7,0⟩],[1],[],[2,3,4,5,6,7],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_mean_equal : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,60,50,45,false⟩,[⟨⟨1,1,48,20,false⟩,true,true,false,0⟩,⟨⟨2,2,72,20,false⟩,true,true,false,0⟩,⟨⟨3,3,100,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],4800,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_second_equal : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,48,20,false⟩,true,true,false,0⟩,⟨⟨2,2,96,20,false⟩,true,true,false,0⟩,⟨⟨3,3,97,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩],[],[],[1,2,3],4800,[1,2,3],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_cap_equal : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,45,20,false⟩,true,true,false,0⟩,⟨⟨2,2,60,20,false⟩,true,true,false,0⟩,⟨⟨3,3,80,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩],[],[],[1,2,3],4500,[1,2,3],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_all_three_equal : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,45,20,false⟩,true,true,false,0⟩,⟨⟨2,2,90,20,false⟩,true,true,false,0⟩,⟨⟨3,3,99,20,false⟩,true,true,false,0⟩,⟨⟨4,4,99,20,false⟩,true,true,false,0⟩,⟨⟨5,5,99,20,false⟩,true,true,false,0⟩,⟨⟨6,6,99,20,false⟩,true,true,false,0⟩,⟨⟨7,7,99,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5,6,7],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩,⟨6,0⟩,⟨7,0⟩],[],[],[1,2,3,4,5,6,7],4500,[1,2,3,4,5,6,7],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,3,3⟩,⟨5,3,3⟩,⟨6,3,3⟩,⟨7,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mean_above : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,60,50,45,false⟩,[⟨⟨1,1,49,20,false⟩,true,true,false,0⟩,⟨⟨2,2,72,20,false⟩,true,true,false,0⟩,⟨⟨3,3,100,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],4900,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_second_above : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,49,20,false⟩,true,true,false,0⟩,⟨⟨2,2,96,20,false⟩,true,true,false,0⟩,⟨⟨3,3,97,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩],[],[],[1,2,3],4900,[1,2,3],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_cap_above : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,46,20,false⟩,true,true,false,0⟩,⟨⟨2,2,60,20,false⟩,true,true,false,0⟩,⟨⟨3,3,80,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩],[],[],[1,2,3],4600,[1,2,3],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_all_three_above : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,46,20,false⟩,true,true,false,0⟩,⟨⟨2,2,90,20,false⟩,true,true,false,0⟩,⟨⟨3,3,99,20,false⟩,true,true,false,0⟩,⟨⟨4,4,99,20,false⟩,true,true,false,0⟩,⟨⟨5,5,99,20,false⟩,true,true,false,0⟩,⟨⟨6,6,99,20,false⟩,true,true,false,0⟩,⟨⟨7,7,99,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5,6,7],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩,⟨6,0⟩,⟨7,0⟩],[],[],[1,2,3,4,5,6,7],4600,[1,2,3,4,5,6,7],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,3,3⟩,⟨5,3,3⟩,⟨6,3,3⟩,⟨7,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_cap_budget_default : assess
    ⟨⟨true,50,10,1⟩,⟨120,0,50,50,45,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3],[⟨1,4⟩,⟨2,0⟩,⟨3,0⟩],[1],[],[2,3],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_cap_limit_overrides_budget : assess
    ⟨⟨true,50,10,1⟩,⟨120,100,50,50,45,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩],[],[],[1,2,3],5000,[1,2,3],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_cap_sme_raw_price : assess
    ⟨⟨true,50,20,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,50,20,true⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩],[],[],[1,2,3],4000,[1,2,3],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_cap_above_machine_precision : assess
    ⟨⟨true,50,10,1⟩,⟨1000000000000000000,0,50,50,45,false⟩,[⟨⟨1,1,449999999999999999,20,false⟩,true,true,false,0⟩,⟨⟨2,2,600000000000000000,20,false⟩,true,true,false,0⟩,⟨⟨3,3,800000000000000000,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3],[⟨1,4⟩,⟨2,0⟩,⟨3,0⟩],[1],[],[2,3],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_00 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,false,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_01 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,65,50,45,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,false,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,1⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_02 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,65,45,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,false,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,2⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_03 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,65,65,45,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,false,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,3⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_04 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,65,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,false,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,4⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_05 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,65,50,65,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,false,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,5⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_06 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,65,65,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,false,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,6⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_07 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,65,65,65,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,false,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,7⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_08 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,true,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,8⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_09 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,65,50,45,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,true,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,9⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_10 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,65,45,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,true,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,10⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_11 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,65,65,45,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,true,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,11⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_12 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,65,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,true,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,12⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_13 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,65,50,65,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,true,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,13⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_14 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,65,65,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,true,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,14⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_mask_15 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,65,65,65,false⟩,[⟨⟨1,1,50,20,false⟩,true,true,true,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,15⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],5000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_expert_0 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,70,20,false⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,true,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,8⟩,⟨4,0⟩],[3],[],[1,2,4],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_short_after_review_0 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,35,20,false⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3],[⟨1,7⟩,⟨2,0⟩,⟨3,0⟩],[1],[],[2,3],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_expert_1 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,70,20,false⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,true,1⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,8⟩,⟨4,0⟩],[],[],[1,2,3,4],7000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_short_after_review_1 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,35,20,false⟩,true,true,false,1⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3],[⟨1,7⟩,⟨2,0⟩,⟨3,0⟩],[],[],[1,2,3],3500,[1,2,3],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_expert_2 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,70,20,false⟩,true,true,false,0⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,true,2⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,8⟩,⟨4,0⟩],[],[3],[1,2,4],7000,[1,2,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨4,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_short_after_review_2 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,35,20,false⟩,true,true,false,2⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.shortValid,[1,2,3],[⟨1,7⟩,⟨2,0⟩,⟨3,0⟩],[],[1],[2,3],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_inert_review_code : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,70,20,false⟩,true,true,false,2⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],7000,[1,2,3,4],[⟨1,1,1⟩,⟨2,2,2⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_pending_before_short : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨8,8,10,20,false⟩,true,true,false,2⟩,⟨⟨2,2,40,20,false⟩,true,true,false,0⟩,⟨⟨1,1,83,20,false⟩,true,true,false,0⟩,⟨⟨9,9,98,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[8,2,1,9],[⟨8,7⟩,⟨2,4⟩,⟨1,0⟩,⟨9,0⟩],[2],[8],[1,9],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_pending_before_scoring : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨7,7,10,20,false⟩,true,true,false,2⟩,⟨⟨2,2,40,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩,⟨⟨11,11,85,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[7,2,3,4,11],[⟨7,7⟩,⟨2,4⟩,⟨3,0⟩,⟨4,0⟩,⟨11,0⟩],[2],[7],[3,4,11],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_pending_two_together : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,10,20,false⟩,true,true,false,0⟩,⟨⟨2,2,20,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,4,99,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3,4],[⟨1,5⟩,⟨2,5⟩,⟨3,0⟩,⟨4,0⟩],[1,2],[],[3,4],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_short_after_brand_removed : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,30,20,false⟩,true,true,false,2⟩,⟨⟨2,2,80,20,false⟩,true,true,false,0⟩,⟨⟨3,3,90,20,false⟩,true,true,false,0⟩,⟨⟨4,3,93,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.shortValid,[1,2,3,4],[⟨1,7⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[1],[2,3,4],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_second_tied_multiplicity : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,46,20,false⟩,true,true,false,0⟩,⟨⟨2,2,46,20,false⟩,true,true,false,0⟩,⟨⟨3,3,99,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],4600,[1,2,3,4],[⟨1,1,1⟩,⟨2,1,1⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨true,true⟩⟩ := by decide +kernel

theorem test_second_tied_rejected_multiplicity : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,46,20,false⟩,true,true,false,2⟩,⟨⟨2,2,46,20,false⟩,true,true,false,2⟩,⟨⟨3,3,99,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],4600,[1,2,3,4],[⟨1,1,1⟩,⟨2,1,1⟩,⟨3,3,3⟩,⟨4,4,4⟩],⟨true,true⟩⟩ := by decide +kernel

theorem test_second_flat_multiplicity : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,55,20,false⟩,true,true,false,0⟩,⟨⟨2,2,55,20,false⟩,true,true,false,0⟩,⟨⟨3,3,55,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩],[],[],[1,2,3],5500,[1,2,3],[⟨1,1,1⟩,⟨2,1,1⟩,⟨3,1,1⟩],⟨true,true⟩⟩ := by decide +kernel

theorem test_second_tied_distinct : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,true⟩,[⟨⟨1,1,46,20,false⟩,true,true,false,0⟩,⟨⟨2,2,46,20,false⟩,true,true,false,0⟩,⟨⟨3,3,99,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3,4],[⟨1,2⟩,⟨2,2⟩,⟨3,0⟩,⟨4,0⟩],[1,2],[],[3,4],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_second_tied_rejected_distinct : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,true⟩,[⟨⟨1,1,46,20,false⟩,true,true,false,2⟩,⟨⟨2,2,46,20,false⟩,true,true,false,2⟩,⟨⟨3,3,99,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.shortValid,[1,2,3,4],[⟨1,2⟩,⟨2,2⟩,⟨3,0⟩,⟨4,0⟩],[],[1,2],[3,4],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_second_flat_distinct : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,true⟩,[⟨⟨1,1,55,20,false⟩,true,true,false,0⟩,⟨⟨2,2,55,20,false⟩,true,true,false,0⟩,⟨⟨3,3,55,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩],[],[],[1,2,3],5500,[1,2,3],[⟨1,1,1⟩,⟨2,1,1⟩,⟨3,1,1⟩],⟨true,true⟩⟩ := by decide +kernel

theorem test_second_upper_tie : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,46,20,false⟩,true,true,false,0⟩,⟨⟨2,2,98,20,false⟩,true,true,false,0⟩,⟨⟨3,3,98,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3],[⟨1,2⟩,⟨2,0⟩,⟨3,0⟩],[1],[],[2,3],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_frozen_second : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,20,20,false⟩,true,true,false,2⟩,⟨⟨2,2,46,20,false⟩,true,true,false,2⟩,⟨⟨3,3,94,20,false⟩,true,true,false,0⟩,⟨⟨4,4,99,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,7⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[1],[2,3,4],4600,[2,3,4],[⟨2,1,1⟩,⟨3,2,2⟩,⟨4,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_resampled_second : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨2,2,46,20,false⟩,true,true,false,2⟩,⟨⟨3,3,94,20,false⟩,true,true,false,0⟩,⟨⟨4,4,99,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.shortValid,[2,3,4],[⟨2,2⟩,⟨3,0⟩,⟨4,0⟩],[],[2],[3,4],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_frozen_mean : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,60,50,45,false⟩,[⟨⟨1,1,20,20,false⟩,true,true,false,2⟩,⟨⟨2,2,47,20,false⟩,true,true,false,2⟩,⟨⟨3,3,72,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩,⟨⟨5,5,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5],[⟨1,7⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩],[],[1],[2,3,4,5],4700,[2,3,4,5],[⟨2,1,1⟩,⟨3,2,2⟩,⟨4,3,3⟩,⟨5,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_resampled_mean : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,60,50,45,false⟩,[⟨⟨2,2,47,20,false⟩,true,true,false,2⟩,⟨⟨3,3,72,20,false⟩,true,true,false,0⟩,⟨⟨4,4,100,20,false⟩,true,true,false,0⟩,⟨⟨5,5,100,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[2,3,4,5],[⟨2,1⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩],[],[2],[3,4,5],7200,[3,4,5],[⟨3,1,1⟩,⟨4,2,2⟩,⟨5,2,2⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_flip_original : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],10000,[1,3,4],[⟨1,1,1⟩,⟨3,2,2⟩,⟨4,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_flip_external_0 : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,5,88,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,4⟩],[5],[],[1,2,3,4],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_flip_same_y_0 : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,3,88,0,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,4⟩],[5],[],[1,2,3,4],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_flip_sme_expert_0 : assess
    ⟨⟨true,50,20,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,5,110,20,true⟩,true,true,true,0⟩],[]⟩ =
    ⟨.review,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,8⟩],[5],[],[1,2,3,4],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_flip_external_1 : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,5,88,20,false⟩,true,true,false,1⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,4⟩],[],[],[1,2,3,4,5],8800,[2,3,4,5],[⟨2,1,1⟩,⟨3,3,3⟩,⟨4,4,4⟩,⟨5,2,2⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_flip_same_y_1 : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,3,88,0,false⟩,true,true,false,1⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,4⟩],[],[],[1,2,3,4,5],8800,[2,3,4],[⟨2,1,1⟩,⟨3,2,2⟩,⟨4,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_flip_sme_expert_1 : assess
    ⟨⟨true,50,20,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,5,110,20,true⟩,true,true,true,1⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,8⟩],[],[],[1,2,3,4,5],8800,[2,3,4,5],[⟨2,1,1⟩,⟨3,3,3⟩,⟨4,4,4⟩,⟨5,2,2⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_flip_external_2 : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,5,88,20,false⟩,true,true,false,2⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,4⟩],[],[5],[1,2,3,4],10000,[1,3,4],[⟨1,1,1⟩,⟨3,2,2⟩,⟨4,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_flip_same_y_2 : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,3,88,0,false⟩,true,true,false,2⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,4⟩],[],[5],[1,2,3,4],10000,[1,3,4],[⟨1,1,1⟩,⟨3,2,2⟩,⟨4,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_flip_sme_expert_2 : assess
    ⟨⟨true,50,20,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,5,110,20,true⟩,true,true,true,2⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,8⟩],[],[5],[1,2,3,4],10000,[1,3,4],[⟨1,1,1⟩,⟨3,2,2⟩,⟨4,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_flip_sme_unflagged : assess
    ⟨⟨true,50,20,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,5,110,20,true⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩],[],[],[1,2,3,4,5],8800,[2,3,4,5],[⟨2,1,1⟩,⟨3,3,3⟩,⟨4,4,4⟩,⟨5,2,2⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_flip_permuted : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨5,5,88,20,false⟩,true,true,false,1⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨1,1,100,35,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[5,4,3,2,1],[⟨5,4⟩,⟨4,0⟩,⟨3,0⟩,⟨2,0⟩,⟨1,0⟩],[],[],[5,4,3,2,1],8800,[5,4,3,2],[⟨5,2,2⟩,⟨4,4,4⟩,⟨3,3,3⟩,⟨2,1,1⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_pending : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.brandPending,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],10000,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_choose_first : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩],[1]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],10000,[1,3,4],[⟨1,1,1⟩,⟨3,2,2⟩,⟨4,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_choose_second : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩],[2]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],10000,[2,3,4],[⟨2,1,1⟩,⟨3,2,2⟩,⟨4,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_extraneous : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩],[3]⟩ =
    ⟨.invalidDecision,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],10000,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_unknown : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩],[90]⟩ =
    ⟨.invalidDecision,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],10000,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_duplicate : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩],[1,1]⟩ =
    ⟨.invalidDecision,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],10000,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_choose_both : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩],[1,2]⟩ =
    ⟨.invalidDecision,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],10000,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_unnecessary : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,44,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩],[1]⟩ =
    ⟨.invalidDecision,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],10000,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_nonleader : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,1,140,0,false⟩,true,true,false,0⟩],[5]⟩ =
    ⟨.invalidDecision,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩],[],[],[1,2,3,4,5],10000,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_two_sparse : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨6,3,110,20,false⟩,true,true,false,0⟩],[2]⟩ =
    ⟨.invalidDecision,[1,2,3,4,6],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨6,0⟩],[],[],[1,2,3,4,6],10000,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_two_exact : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨6,3,110,20,false⟩,true,true,false,0⟩],[6,2]⟩ =
    ⟨.ranked,[1,2,3,4,6],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨6,0⟩],[],[],[1,2,3,4,6],10000,[2,4,6],[⟨2,1,1⟩,⟨4,3,3⟩,⟨6,2,2⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_two_repeat : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨6,3,110,20,false⟩,true,true,false,0⟩],[1,1]⟩ =
    ⟨.invalidDecision,[1,2,3,4,6],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨6,0⟩],[],[],[1,2,3,4,6],10000,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_after_rejection : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,3,88,0,false⟩,true,true,false,2⟩],[]⟩ =
    ⟨.brandPending,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,4⟩],[],[5],[1,2,3,4],10000,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_decision_lower_than_global : assess
    ⟨⟨true,50,10,1⟩,⟨200,0,50,50,45,false⟩,[⟨⟨1,1,100,35,false⟩,true,true,false,0⟩,⟨⟨2,1,125,45,false⟩,true,true,false,0⟩,⟨⟨3,3,110,20,false⟩,true,true,false,0⟩,⟨⟨4,4,120,20,false⟩,true,true,false,0⟩,⟨⟨5,5,100,49,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.brandPending,[1,2,3,4,5],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩],[],[],[1,2,3,4,5],10000,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_rank_adjusted_only : assess
    ⟨⟨true,50,10,1⟩,⟨130,0,50,50,45,false⟩,[⟨⟨9,9,90,35,false⟩,true,true,false,0⟩,⟨⟨2,2,100,35,true⟩,true,true,false,0⟩,⟨⟨7,7,120,5,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[9,2,7],[⟨9,0⟩,⟨2,0⟩,⟨7,0⟩],[],[],[9,2,7],9000,[9,2,7],[⟨9,1,1⟩,⟨2,2,1⟩,⟨7,3,3⟩],⟨false,true⟩⟩ := by decide +kernel

theorem test_rank_original_only : assess
    ⟨⟨true,50,10,1⟩,⟨130,0,50,50,45,false⟩,[⟨⟨9,9,100,45,false⟩,true,true,false,0⟩,⟨⟨2,2,100,40,true⟩,true,true,false,0⟩,⟨⟨7,7,120,5,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[9,2,7],[⟨9,0⟩,⟨2,0⟩,⟨7,0⟩],[],[],[9,2,7],9000,[9,2,7],[⟨9,1,2⟩,⟨2,1,1⟩,⟨7,3,3⟩],⟨true,false⟩⟩ := by decide +kernel

theorem test_rank_reverse : assess
    ⟨⟨true,50,20,1⟩,⟨130,0,50,50,45,false⟩,[⟨⟨9,9,100,45,false⟩,true,true,false,0⟩,⟨⟨2,2,110,39,true⟩,true,true,false,0⟩,⟨⟨7,7,120,5,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[9,2,7],[⟨9,0⟩,⟨2,0⟩,⟨7,0⟩],[],[],[9,2,7],8800,[9,2,7],[⟨9,1,2⟩,⟨2,2,1⟩,⟨7,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_rank_three_tie : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,70,20,false⟩,true,true,false,0⟩,⟨⟨2,2,70,20,false⟩,true,true,false,0⟩,⟨⟨3,3,70,20,false⟩,true,true,false,0⟩,⟨⟨4,4,90,20,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],7000,[1,2,3,4],[⟨1,1,1⟩,⟨2,1,1⟩,⟨3,1,1⟩,⟨4,4,4⟩],⟨true,true⟩⟩ := by decide +kernel

theorem test_rank_fractional_unit : assess
    ⟨⟨true,50,10,2⟩,⟨100,0,50,50,45,false⟩,[⟨⟨9,9,80,61,false⟩,true,true,false,0⟩,⟨⟨1,1,91,71,false⟩,true,true,false,0⟩,⟨⟨6,6,99,89,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[9,1,6],[⟨9,0⟩,⟨1,0⟩,⟨6,0⟩],[],[],[9,1,6],8000,[9,1,6],[⟨9,2,2⟩,⟨1,3,3⟩,⟨6,1,1⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_rank_services : assess
    ⟨⟨false,10,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨4,0,75,74,false⟩,true,true,false,0⟩,⟨⟨2,0,78,74,false⟩,true,true,false,0⟩,⟨⟨7,0,99,80,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[4,2,7],[⟨4,0⟩,⟨2,0⟩,⟨7,0⟩],[],[],[4,2,7],7500,[4,2,7],[⟨4,2,2⟩,⟨2,3,3⟩,⟨7,1,1⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_entry_None_0 : assess
    ⟨⟨true,50,10,1⟩,⟨1000,0,50,50,45,false⟩,[⟨⟨1,1,450,0,false⟩,true,true,false,0⟩,⟨⟨2,2,900,34,false⟩,true,true,false,0⟩,⟨⟨3,2,1000,37,false⟩,true,true,false,0⟩,⟨⟨4,3,990,10,false⟩,true,true,false,0⟩,⟨⟨5,4,980,10,false⟩,true,true,false,0⟩,⟨⟨6,5,985,10,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5,6],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩,⟨6,0⟩],[],[],[1,2,3,4,5,6],45000,[1,3,4,5,6],[⟨1,2,2⟩,⟨3,1,1⟩,⟨4,5,5⟩,⟨5,3,3⟩,⟨6,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_entry_994_0 : assess
    ⟨⟨true,50,10,1⟩,⟨1000,0,50,50,45,false⟩,[⟨⟨1,1,450,0,false⟩,true,true,false,0⟩,⟨⟨2,2,900,34,false⟩,true,true,false,0⟩,⟨⟨3,2,1000,37,false⟩,true,true,false,0⟩,⟨⟨4,3,990,10,false⟩,true,true,false,0⟩,⟨⟨5,4,980,10,false⟩,true,true,false,0⟩,⟨⟨6,5,985,10,false⟩,true,true,false,0⟩,⟨⟨7,4,994,0,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5,6,7],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩,⟨6,0⟩,⟨7,0⟩],[],[],[1,2,3,4,5,6,7],45000,[1,3,4,5,6],[⟨1,2,2⟩,⟨3,1,1⟩,⟨4,5,5⟩,⟨5,3,3⟩,⟨6,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_entry_995_0 : assess
    ⟨⟨true,50,10,1⟩,⟨1000,0,50,50,45,false⟩,[⟨⟨1,1,450,0,false⟩,true,true,false,0⟩,⟨⟨2,2,900,34,false⟩,true,true,false,0⟩,⟨⟨3,2,1000,37,false⟩,true,true,false,0⟩,⟨⟨4,3,990,10,false⟩,true,true,false,0⟩,⟨⟨5,4,980,10,false⟩,true,true,false,0⟩,⟨⟨6,5,985,10,false⟩,true,true,false,0⟩,⟨⟨7,4,995,0,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5,6,7],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩,⟨6,0⟩,⟨7,0⟩],[],[],[1,2,3,4,5,6,7],45000,[1,3,4,5,6],[⟨1,2,2⟩,⟨3,1,1⟩,⟨4,5,5⟩,⟨5,3,3⟩,⟨6,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_entry_996_0 : assess
    ⟨⟨true,50,10,1⟩,⟨1000,0,50,50,45,false⟩,[⟨⟨1,1,450,0,false⟩,true,true,false,0⟩,⟨⟨2,2,900,34,false⟩,true,true,false,0⟩,⟨⟨3,2,1000,37,false⟩,true,true,false,0⟩,⟨⟨4,3,990,10,false⟩,true,true,false,0⟩,⟨⟨5,4,980,10,false⟩,true,true,false,0⟩,⟨⟨6,5,985,10,false⟩,true,true,false,0⟩,⟨⟨7,4,996,0,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3,4,5,6,7],[⟨1,1⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩,⟨6,0⟩,⟨7,0⟩],[1],[],[2,3,4,5,6,7],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_entry_996_1 : assess
    ⟨⟨true,50,10,1⟩,⟨1000,0,50,50,45,false⟩,[⟨⟨1,1,450,0,false⟩,true,true,false,1⟩,⟨⟨2,2,900,34,false⟩,true,true,false,0⟩,⟨⟨3,2,1000,37,false⟩,true,true,false,0⟩,⟨⟨4,3,990,10,false⟩,true,true,false,0⟩,⟨⟨5,4,980,10,false⟩,true,true,false,0⟩,⟨⟨6,5,985,10,false⟩,true,true,false,0⟩,⟨⟨7,4,996,0,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5,6,7],[⟨1,1⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩,⟨6,0⟩,⟨7,0⟩],[],[],[1,2,3,4,5,6,7],45000,[1,3,4,5,6],[⟨1,2,2⟩,⟨3,1,1⟩,⟨4,5,5⟩,⟨5,3,3⟩,⟨6,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_entry_996_2 : assess
    ⟨⟨true,50,10,1⟩,⟨1000,0,50,50,45,false⟩,[⟨⟨1,1,450,0,false⟩,true,true,false,2⟩,⟨⟨2,2,900,34,false⟩,true,true,false,0⟩,⟨⟨3,2,1000,37,false⟩,true,true,false,0⟩,⟨⟨4,3,990,10,false⟩,true,true,false,0⟩,⟨⟨5,4,980,10,false⟩,true,true,false,0⟩,⟨⟨6,5,985,10,false⟩,true,true,false,0⟩,⟨⟨7,4,996,0,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4,5,6,7],[⟨1,1⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩,⟨5,0⟩,⟨6,0⟩,⟨7,0⟩],[],[1],[2,3,4,5,6,7],90000,[2,4,5,6],[⟨2,1,1⟩,⟨4,4,4⟩,⟨5,2,2⟩,⟨6,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_own_90_0 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,45,0,false⟩,true,true,false,0⟩,⟨⟨2,2,90,27,false⟩,true,true,false,0⟩,⟨⟨3,3,99,30,false⟩,true,true,false,0⟩,⟨⟨4,4,100,0,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],4500,[1,2,3,4],[⟨1,3,3⟩,⟨2,2,2⟩,⟨3,1,1⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_own_90_2 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,45,0,false⟩,true,true,false,2⟩,⟨⟨2,2,90,27,false⟩,true,true,false,0⟩,⟨⟨3,3,99,30,false⟩,true,true,false,0⟩,⟨⟨4,4,100,0,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,0⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],4500,[1,2,3,4],[⟨1,3,3⟩,⟨2,2,2⟩,⟨3,1,1⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_own_91_0 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,45,0,false⟩,true,true,false,0⟩,⟨⟨2,2,91,27,false⟩,true,true,false,0⟩,⟨⟨3,3,99,30,false⟩,true,true,false,0⟩,⟨⟨4,4,100,0,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.review,[1,2,3,4],[⟨1,2⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[1],[],[2,3,4],0,[],[],⟨false,false⟩⟩ := by decide +kernel

theorem test_own_91_1 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,45,0,false⟩,true,true,false,1⟩,⟨⟨2,2,91,27,false⟩,true,true,false,0⟩,⟨⟨3,3,99,30,false⟩,true,true,false,0⟩,⟨⟨4,4,100,0,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,2⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[],[1,2,3,4],4500,[1,2,3,4],[⟨1,3,3⟩,⟨2,2,2⟩,⟨3,1,1⟩,⟨4,4,4⟩],⟨false,false⟩⟩ := by decide +kernel

theorem test_own_91_2 : assess
    ⟨⟨true,50,10,1⟩,⟨100,0,50,50,45,false⟩,[⟨⟨1,1,45,0,false⟩,true,true,false,2⟩,⟨⟨2,2,91,27,false⟩,true,true,false,0⟩,⟨⟨3,3,99,30,false⟩,true,true,false,0⟩,⟨⟨4,4,100,0,false⟩,true,true,false,0⟩],[]⟩ =
    ⟨.ranked,[1,2,3,4],[⟨1,2⟩,⟨2,0⟩,⟨3,0⟩,⟨4,0⟩],[],[1],[2,3,4],9100,[2,3,4],[⟨2,1,1⟩,⟨3,2,2⟩,⟨4,3,3⟩],⟨false,false⟩⟩ := by decide +kernel

end RuleGauge.AuditReplay
