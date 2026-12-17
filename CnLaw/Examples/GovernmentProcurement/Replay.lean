-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Examples.GovernmentProcurement.RuleGauge
open RuleGauge
namespace RuleGauge.Replay

set_option maxHeartbeats 4000000

def equalRow (x y : Row) : Bool :=
  x.id == y.id && x.adjusted == y.adjusted &&
  x.den != 0 && y.den != 0 && x.num * y.den == x.den * y.num &&
  x.brandTop == y.brandTop && x.globalTop == y.globalTop

def sameRows : List Row → List Row → Bool
  | [], [] => true
  | x::xs, y::ys => equalRow x y && sameRows xs ys
  | _, _ => false

def agrees (w d : Nat) (xs : List Bid) (b : Nat) (rs : List Row) : Bool :=
  let c : Config := ⟨true,w,d,1⟩
  Cases.accepted c xs && base d xs == b && sameRows (xs.map (row c xs)) rs


theorem verify_policy_d10 : agrees 50 10
    [⟨1,1,100,35,false⟩,⟨2,2,125,44,false⟩,⟨3,3,110,22,true⟩]
    9900 [⟨1,10000,169,2,true,true⟩,⟨2,12500,418,5,true,false⟩,⟨3,9900,72,1,true,false⟩] = true := by decide +kernel

theorem verify_policy_d11 : agrees 50 11
    [⟨1,1,100,35,false⟩,⟨2,2,125,44,false⟩,⟨3,3,110,22,true⟩]
    9790 [⟨1,10000,1679,20,true,true⟩,⟨2,12500,2079,25,true,false⟩,⟨3,9790,72,1,true,false⟩] = true := by decide +kernel

theorem verify_policy_d12 : agrees 50 12
    [⟨1,1,100,35,false⟩,⟨2,2,125,44,false⟩,⟨3,3,110,22,true⟩]
    9680 [⟨1,10000,417,5,true,true⟩,⟨2,12500,2068,25,true,false⟩,⟨3,9680,72,1,true,false⟩] = true := by decide +kernel

theorem verify_policy_d13 : agrees 50 13
    [⟨1,1,100,35,false⟩,⟨2,2,125,44,false⟩,⟨3,3,110,22,true⟩]
    9570 [⟨1,10000,1657,20,true,true⟩,⟨2,12500,2057,25,true,false⟩,⟨3,9570,72,1,true,false⟩] = true := by decide +kernel

theorem verify_policy_d14 : agrees 50 14
    [⟨1,1,100,35,false⟩,⟨2,2,125,44,false⟩,⟨3,3,110,22,true⟩]
    9460 [⟨1,10000,823,10,true,true⟩,⟨2,12500,2046,25,true,false⟩,⟨3,9460,72,1,true,false⟩] = true := by decide +kernel

theorem verify_policy_d15 : agrees 50 15
    [⟨1,1,100,35,false⟩,⟨2,2,125,44,false⟩,⟨3,3,110,22,true⟩]
    9350 [⟨1,10000,327,4,true,true⟩,⟨2,12500,407,5,true,false⟩,⟨3,9350,72,1,true,false⟩] = true := by decide +kernel

theorem verify_policy_d16 : agrees 50 16
    [⟨1,1,100,35,false⟩,⟨2,2,125,44,false⟩,⟨3,3,110,22,true⟩]
    9240 [⟨1,10000,406,5,true,true⟩,⟨2,12500,2024,25,true,false⟩,⟨3,9240,72,1,true,false⟩] = true := by decide +kernel

theorem verify_policy_d17 : agrees 50 17
    [⟨1,1,100,35,false⟩,⟨2,2,125,44,false⟩,⟨3,3,110,22,true⟩]
    9130 [⟨1,10000,1613,20,true,true⟩,⟨2,12500,2013,25,true,false⟩,⟨3,9130,72,1,true,false⟩] = true := by decide +kernel

theorem verify_policy_d18 : agrees 50 18
    [⟨1,1,100,35,false⟩,⟨2,2,125,44,false⟩,⟨3,3,110,22,true⟩]
    9020 [⟨1,10000,801,10,true,true⟩,⟨2,12500,2002,25,true,false⟩,⟨3,9020,72,1,true,false⟩] = true := by decide +kernel

theorem verify_policy_d19 : agrees 50 19
    [⟨1,1,100,35,false⟩,⟨2,2,125,44,false⟩,⟨3,3,110,22,true⟩]
    8910 [⟨1,10000,1591,20,true,false⟩,⟨2,12500,1991,25,true,true⟩,⟨3,8910,72,1,true,false⟩] = true := by decide +kernel

theorem verify_policy_d20 : agrees 50 20
    [⟨1,1,100,35,false⟩,⟨2,2,125,44,false⟩,⟨3,3,110,22,true⟩]
    8800 [⟨1,10000,79,1,true,false⟩,⟨2,12500,396,5,true,true⟩,⟨3,8800,72,1,true,false⟩] = true := by decide +kernel

theorem verify_brand_before : agrees 50 10
    [⟨1,1,100,35,false⟩,⟨2,1,125,44,false⟩,⟨3,2,110,20,false⟩,⟨4,3,120,20,false⟩]
    10000 [⟨1,10000,85,1,true,true⟩,⟨2,12500,84,1,false,false⟩,⟨3,11000,720,11,true,false⟩,⟨4,12000,185,3,true,false⟩] = true := by decide +kernel

theorem verify_brand_entry_p88 : agrees 50 10
    [⟨1,1,100,35,false⟩,⟨2,1,125,44,false⟩,⟨3,2,110,20,false⟩,⟨4,3,120,20,false⟩,⟨5,4,88,20,false⟩]
    8800 [⟨1,10000,79,1,false,false⟩,⟨2,12500,396,5,true,true⟩,⟨3,11000,60,1,true,false⟩,⟨4,12000,170,3,true,false⟩,⟨5,8800,70,1,true,false⟩] = true := by decide +kernel

theorem verify_brand_entry_p90 : agrees 50 10
    [⟨1,1,100,35,false⟩,⟨2,1,125,44,false⟩,⟨3,2,110,20,false⟩,⟨4,3,120,20,false⟩,⟨5,4,90,20,false⟩]
    9000 [⟨1,10000,80,1,true,true⟩,⟨2,12500,80,1,true,true⟩,⟨3,11000,670,11,true,false⟩,⟨4,12000,115,2,true,false⟩,⟨5,9000,70,1,true,false⟩] = true := by decide +kernel

theorem verify_brand_entry_p100 : agrees 50 10
    [⟨1,1,100,35,false⟩,⟨2,1,125,44,false⟩,⟨3,2,110,20,false⟩,⟨4,3,120,20,false⟩,⟨5,4,100,20,false⟩]
    10000 [⟨1,10000,85,1,true,true⟩,⟨2,12500,84,1,false,false⟩,⟨3,11000,720,11,true,false⟩,⟨4,12000,185,3,true,false⟩,⟨5,10000,70,1,true,false⟩] = true := by decide +kernel

theorem verify_brand_entry_loses_own_group : agrees 50 10
    [⟨1,1,100,35,false⟩,⟨2,1,125,44,false⟩,⟨3,2,110,20,false⟩,⟨4,3,120,20,false⟩,⟨5,2,88,0,false⟩]
    8800 [⟨1,10000,79,1,false,false⟩,⟨2,12500,396,5,true,true⟩,⟨3,11000,60,1,true,false⟩,⟨4,12000,170,3,true,false⟩,⟨5,8800,50,1,false,false⟩] = true := by decide +kernel

theorem verify_cross_d10_low : agrees 50 10
    [⟨1,1,9000,35,false⟩,⟨2,2,11250,44,false⟩,⟨3,3,8999,22,true⟩]
    809910 [⟨1,900000,15999,200,true,false⟩,⟨2,1125000,19999,250,true,true⟩,⟨3,809910,72,1,true,false⟩] = true := by decide +kernel

theorem verify_cross_d10_tie : agrees 50 10
    [⟨1,1,9000,35,false⟩,⟨2,2,11250,44,false⟩,⟨3,3,9000,22,true⟩]
    810000 [⟨1,900000,80,1,true,true⟩,⟨2,1125000,80,1,true,true⟩,⟨3,810000,72,1,true,false⟩] = true := by decide +kernel

theorem verify_cross_d10_high : agrees 50 10
    [⟨1,1,9000,35,false⟩,⟨2,2,11250,44,false⟩,⟨3,3,9001,22,true⟩]
    810090 [⟨1,900000,16001,200,true,true⟩,⟨2,1125000,20001,250,true,false⟩,⟨3,810090,72,1,true,false⟩] = true := by decide +kernel

theorem verify_cross_d15_low : agrees 50 15
    [⟨1,1,8500,35,false⟩,⟨2,2,10625,44,false⟩,⟨3,3,8999,22,true⟩]
    764915 [⟨1,850000,15999,200,true,false⟩,⟨2,1062500,19999,250,true,true⟩,⟨3,764915,72,1,true,false⟩] = true := by decide +kernel

theorem verify_cross_d15_tie : agrees 50 15
    [⟨1,1,8500,35,false⟩,⟨2,2,10625,44,false⟩,⟨3,3,9000,22,true⟩]
    765000 [⟨1,850000,80,1,true,true⟩,⟨2,1062500,80,1,true,true⟩,⟨3,765000,72,1,true,false⟩] = true := by decide +kernel

theorem verify_cross_d15_high : agrees 50 15
    [⟨1,1,8500,35,false⟩,⟨2,2,10625,44,false⟩,⟨3,3,9001,22,true⟩]
    765085 [⟨1,850000,16001,200,true,true⟩,⟨2,1062500,20001,250,true,false⟩,⟨3,765085,72,1,true,false⟩] = true := by decide +kernel

theorem verify_cross_d20_low : agrees 50 20
    [⟨1,1,8000,35,false⟩,⟨2,2,10000,44,false⟩,⟨3,3,8999,22,true⟩]
    719920 [⟨1,800000,15999,200,true,false⟩,⟨2,1000000,19999,250,true,true⟩,⟨3,719920,72,1,true,false⟩] = true := by decide +kernel

theorem verify_cross_d20_tie : agrees 50 20
    [⟨1,1,8000,35,false⟩,⟨2,2,10000,44,false⟩,⟨3,3,9000,22,true⟩]
    720000 [⟨1,800000,80,1,true,true⟩,⟨2,1000000,80,1,true,true⟩,⟨3,720000,72,1,true,false⟩] = true := by decide +kernel

theorem verify_cross_d20_high : agrees 50 20
    [⟨1,1,8000,35,false⟩,⟨2,2,10000,44,false⟩,⟨3,3,9001,22,true⟩]
    720080 [⟨1,800000,16001,200,true,true⟩,⟨2,1000000,20001,250,true,false⟩,⟨3,720080,72,1,true,false⟩] = true := by decide +kernel

theorem verify_sme_pair_d10 : agrees 50 10
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,75,0,false⟩]
    7500 [⟨1,9000,230,3,true,false⟩,⟨2,11250,232,3,true,true⟩,⟨3,7500,50,1,true,false⟩] = true := by decide +kernel

theorem verify_sme_pair_d11 : agrees 50 11
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,75,0,false⟩]
    7500 [⟨1,8900,6865,89,true,false⟩,⟨2,11125,6916,89,true,true⟩,⟨3,7500,50,1,true,false⟩] = true := by decide +kernel

theorem verify_sme_pair_d12 : agrees 50 12
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,75,0,false⟩]
    7500 [⟨1,8800,3415,44,true,false⟩,⟨2,11000,859,11,true,true⟩,⟨3,7500,50,1,true,false⟩] = true := by decide +kernel

theorem verify_sme_pair_d13 : agrees 50 13
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,75,0,false⟩]
    7500 [⟨1,8700,2265,29,true,false⟩,⟨2,10875,2276,29,true,true⟩,⟨3,7500,50,1,true,false⟩] = true := by decide +kernel

theorem verify_sme_pair_d14 : agrees 50 14
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,75,0,false⟩]
    7500 [⟨1,8600,3380,43,true,false⟩,⟨2,10750,3392,43,true,true⟩,⟨3,7500,50,1,true,false⟩] = true := by decide +kernel

theorem verify_sme_pair_d15 : agrees 50 15
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,75,0,false⟩]
    7500 [⟨1,8500,1345,17,true,false⟩,⟨2,10625,1348,17,true,true⟩,⟨3,7500,50,1,true,false⟩] = true := by decide +kernel

theorem verify_sme_pair_d16 : agrees 50 16
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,75,0,false⟩]
    7500 [⟨1,8400,1115,14,true,false⟩,⟨2,10500,558,7,true,true⟩,⟨3,7500,50,1,true,false⟩] = true := by decide +kernel

theorem verify_sme_pair_d17 : agrees 50 17
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,75,0,false⟩]
    7500 [⟨1,8300,6655,83,true,true⟩,⟨2,10375,6652,83,true,false⟩,⟨3,7500,50,1,true,false⟩] = true := by decide +kernel

theorem verify_sme_pair_d18 : agrees 50 18
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,75,0,false⟩]
    7500 [⟨1,8200,3310,41,true,true⟩,⟨2,10250,3304,41,true,false⟩,⟨3,7500,50,1,true,false⟩] = true := by decide +kernel

theorem verify_sme_pair_d19 : agrees 50 19
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,75,0,false⟩]
    7500 [⟨1,8100,2195,27,true,true⟩,⟨2,10125,2188,27,true,false⟩,⟨3,7500,50,1,true,false⟩] = true := by decide +kernel

theorem verify_sme_pair_d20 : agrees 50 20
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,75,0,false⟩]
    7500 [⟨1,8000,655,8,true,true⟩,⟨2,10000,163,2,true,false⟩,⟨3,7500,50,1,true,false⟩] = true := by decide +kernel

theorem verify_weight_30_before : agrees 30 10
    [⟨1,1,1738,1,false⟩,⟨2,1,1800,2,false⟩,⟨3,2,1800,0,false⟩,⟨4,3,1800,0,false⟩]
    173800 [⟨1,173800,31,1,true,true⟩,⟨2,180000,929,30,false,false⟩,⟨3,180000,869,30,true,false⟩,⟨4,180000,869,30,true,false⟩] = true := by decide +kernel

theorem verify_weight_30_after : agrees 30 10
    [⟨1,1,1738,1,false⟩,⟨2,1,1800,2,false⟩,⟨3,2,1800,0,false⟩,⟨4,3,1800,0,false⟩,⟨5,4,1681,0,false⟩]
    168100 [⟨1,173800,26084,869,false,false⟩,⟨2,180000,1801,60,true,true⟩,⟨3,180000,1681,60,true,false⟩,⟨4,180000,1681,60,true,false⟩,⟨5,168100,30,1,true,false⟩] = true := by decide +kernel

theorem verify_weight_31_before : agrees 31 10
    [⟨1,1,1858,1,false⟩,⟨2,1,1922,2,false⟩,⟨3,2,1922,0,false⟩,⟨4,3,1922,0,false⟩]
    185800 [⟨1,185800,32,1,true,true⟩,⟨2,192200,991,31,false,false⟩,⟨3,192200,929,31,true,false⟩,⟨4,192200,929,31,true,false⟩] = true := by decide +kernel

theorem verify_weight_31_after : agrees 31 10
    [⟨1,1,1858,1,false⟩,⟨2,1,1922,2,false⟩,⟨3,2,1922,0,false⟩,⟨4,3,1922,0,false⟩,⟨5,4,1799,0,false⟩]
    179900 [⟨1,185800,57627,1858,false,false⟩,⟨2,192200,1923,62,true,true⟩,⟨3,192200,1799,62,true,false⟩,⟨4,192200,1799,62,true,false⟩,⟨5,179900,31,1,true,false⟩] = true := by decide +kernel

theorem verify_weight_40_before : agrees 40 10
    [⟨1,1,3118,1,false⟩,⟨2,1,3200,2,false⟩,⟨3,2,3200,0,false⟩,⟨4,3,3200,0,false⟩]
    311800 [⟨1,311800,41,1,true,true⟩,⟨2,320000,1639,40,false,false⟩,⟨3,320000,1559,40,true,false⟩,⟨4,320000,1559,40,true,false⟩] = true := by decide +kernel

theorem verify_weight_40_after : agrees 40 10
    [⟨1,1,3118,1,false⟩,⟨2,1,3200,2,false⟩,⟨3,2,3200,0,false⟩,⟨4,3,3200,0,false⟩,⟨5,4,3041,0,false⟩]
    304100 [⟨1,311800,62379,1559,false,false⟩,⟨2,320000,3201,80,true,true⟩,⟨3,320000,3041,80,true,false⟩,⟨4,320000,3041,80,true,false⟩,⟨5,304100,40,1,true,false⟩] = true := by decide +kernel

theorem verify_weight_50_before : agrees 50 10
    [⟨1,1,4898,1,false⟩,⟨2,1,5000,2,false⟩,⟨3,2,5000,0,false⟩,⟨4,3,5000,0,false⟩]
    489800 [⟨1,489800,51,1,true,true⟩,⟨2,500000,2549,50,false,false⟩,⟨3,500000,2449,50,true,false⟩,⟨4,500000,2449,50,true,false⟩] = true := by decide +kernel

theorem verify_weight_50_after : agrees 50 10
    [⟨1,1,4898,1,false⟩,⟨2,1,5000,2,false⟩,⟨3,2,5000,0,false⟩,⟨4,3,5000,0,false⟩,⟨5,4,4801,0,false⟩]
    480100 [⟨1,489800,122474,2449,false,false⟩,⟨2,500000,5001,100,true,true⟩,⟨3,500000,4801,100,true,false⟩,⟨4,500000,4801,100,true,false⟩,⟨5,480100,50,1,true,false⟩] = true := by decide +kernel

theorem verify_weight_60_before : agrees 60 10
    [⟨1,1,7078,1,false⟩,⟨2,1,7200,2,false⟩,⟨3,2,7200,0,false⟩,⟨4,3,7200,0,false⟩]
    707800 [⟨1,707800,61,1,true,true⟩,⟨2,720000,3659,60,false,false⟩,⟨3,720000,3539,60,true,false⟩,⟨4,720000,3539,60,true,false⟩] = true := by decide +kernel

theorem verify_weight_60_after : agrees 60 10
    [⟨1,1,7078,1,false⟩,⟨2,1,7200,2,false⟩,⟨3,2,7200,0,false⟩,⟨4,3,7200,0,false⟩,⟨5,4,6961,0,false⟩]
    696100 [⟨1,707800,212369,3539,false,false⟩,⟨2,720000,7201,120,true,true⟩,⟨3,720000,6961,120,true,false⟩,⟨4,720000,6961,120,true,false⟩,⟨5,696100,60,1,true,false⟩] = true := by decide +kernel

theorem verify_weight_70_before : agrees 70 10
    [⟨1,1,9658,1,false⟩,⟨2,1,9800,2,false⟩,⟨3,2,9800,0,false⟩,⟨4,3,9800,0,false⟩]
    965800 [⟨1,965800,71,1,true,true⟩,⟨2,980000,4969,70,false,false⟩,⟨3,980000,4829,70,true,false⟩,⟨4,980000,4829,70,true,false⟩] = true := by decide +kernel

theorem verify_weight_70_after : agrees 70 10
    [⟨1,1,9658,1,false⟩,⟨2,1,9800,2,false⟩,⟨3,2,9800,0,false⟩,⟨4,3,9800,0,false⟩,⟨5,4,9521,0,false⟩]
    952100 [⟨1,965800,338064,4829,false,false⟩,⟨2,980000,9801,140,true,true⟩,⟨3,980000,9521,140,true,false⟩,⟨4,980000,9521,140,true,false⟩,⟨5,952100,70,1,true,false⟩] = true := by decide +kernel

theorem verify_weight_80_before : agrees 80 10
    [⟨1,1,12638,1,false⟩,⟨2,1,12800,2,false⟩,⟨3,2,12800,0,false⟩,⟨4,3,12800,0,false⟩]
    1263800 [⟨1,1263800,81,1,true,true⟩,⟨2,1280000,6479,80,false,false⟩,⟨3,1280000,6319,80,true,false⟩,⟨4,1280000,6319,80,true,false⟩] = true := by decide +kernel

theorem verify_weight_80_after : agrees 80 10
    [⟨1,1,12638,1,false⟩,⟨2,1,12800,2,false⟩,⟨3,2,12800,0,false⟩,⟨4,3,12800,0,false⟩,⟨5,4,12481,0,false⟩]
    1248100 [⟨1,1263800,505559,6319,false,false⟩,⟨2,1280000,12801,160,true,true⟩,⟨3,1280000,12481,160,true,false⟩,⟨4,1280000,12481,160,true,false⟩,⟨5,1248100,80,1,true,false⟩] = true := by decide +kernel

theorem verify_weight_90_before : agrees 90 10
    [⟨1,1,16018,1,false⟩,⟨2,1,16200,2,false⟩,⟨3,2,16200,0,false⟩,⟨4,3,16200,0,false⟩]
    1601800 [⟨1,1601800,91,1,true,true⟩,⟨2,1620000,8189,90,false,false⟩,⟨3,1620000,8009,90,true,false⟩,⟨4,1620000,8009,90,true,false⟩] = true := by decide +kernel

theorem verify_weight_90_after : agrees 90 10
    [⟨1,1,16018,1,false⟩,⟨2,1,16200,2,false⟩,⟨3,2,16200,0,false⟩,⟨4,3,16200,0,false⟩,⟨5,4,15841,0,false⟩]
    1584100 [⟨1,1601800,720854,8009,false,false⟩,⟨2,1620000,16201,180,true,true⟩,⟨3,1620000,15841,180,true,false⟩,⟨4,1620000,15841,180,true,false⟩,⟨5,1584100,90,1,true,false⟩] = true := by decide +kernel

theorem verify_weight_97_before : agrees 97 10
    [⟨1,1,18622,1,false⟩,⟨2,1,18818,2,false⟩,⟨3,2,18818,0,false⟩,⟨4,3,18818,0,false⟩]
    1862200 [⟨1,1862200,98,1,true,true⟩,⟨2,1881800,9505,97,false,false⟩,⟨3,1881800,9311,97,true,false⟩,⟨4,1881800,9311,97,true,false⟩] = true := by decide +kernel

theorem verify_weight_97_after : agrees 97 10
    [⟨1,1,18622,1,false⟩,⟨2,1,18818,2,false⟩,⟨3,2,18818,0,false⟩,⟨4,3,18818,0,false⟩,⟨5,4,18431,0,false⟩]
    1843100 [⟨1,1862200,1806429,18622,false,false⟩,⟨2,1881800,18819,194,true,true⟩,⟨3,1881800,18431,194,true,false⟩,⟨4,1881800,18431,194,true,false⟩,⟨5,1843100,97,1,true,false⟩] = true := by decide +kernel

theorem verify_weight_98_before : agrees 98 10
    [⟨1,1,19010,1,false⟩,⟨2,1,19208,2,false⟩,⟨3,2,19208,0,false⟩,⟨4,3,19208,0,false⟩]
    1901000 [⟨1,1901000,99,1,true,true⟩,⟨2,1920800,9701,98,false,false⟩,⟨3,1920800,9505,98,true,false⟩,⟨4,1920800,9505,98,true,false⟩] = true := by decide +kernel

theorem verify_weight_98_after : agrees 98 10
    [⟨1,1,19010,1,false⟩,⟨2,1,19208,2,false⟩,⟨3,2,19208,0,false⟩,⟨4,3,19208,0,false⟩,⟨5,4,18817,0,false⟩]
    1881700 [⟨1,1901000,931538,9505,false,false⟩,⟨2,1920800,19209,196,true,true⟩,⟨3,1920800,18817,196,true,false⟩,⟨4,1920800,18817,196,true,false⟩,⟨5,1881700,98,1,true,false⟩] = true := by decide +kernel

theorem verify_weight_99_before : agrees 99 20
    [⟨1,1,100,0,false⟩,⟨2,1,102,1,false⟩,⟨3,2,110,0,false⟩,⟨4,3,120,0,false⟩]
    10000 [⟨1,10000,99,1,true,true⟩,⟨2,10200,1667,17,false,false⟩,⟨3,11000,90,1,true,false⟩,⟨4,12000,165,2,true,false⟩] = true := by decide +kernel

theorem verify_weight_99_after : agrees 99 20
    [⟨1,1,100,0,false⟩,⟨2,1,102,1,false⟩,⟨3,2,110,0,false⟩,⟨4,3,120,0,false⟩,⟨5,4,50,0,false⟩]
    5000 [⟨1,10000,99,2,false,false⟩,⟨2,10200,842,17,true,false⟩,⟨3,11000,45,1,true,false⟩,⟨4,12000,165,4,true,false⟩,⟨5,5000,99,1,true,true⟩] = true := by decide +kernel

theorem verify_weight_100_before : agrees 100 20
    [⟨1,1,100,0,false⟩,⟨2,1,102,0,false⟩,⟨3,2,110,0,false⟩,⟨4,3,120,0,false⟩]
    10000 [⟨1,10000,100,1,true,true⟩,⟨2,10200,5000,51,false,false⟩,⟨3,11000,1000,11,true,false⟩,⟨4,12000,250,3,true,false⟩] = true := by decide +kernel

theorem verify_weight_100_after : agrees 100 20
    [⟨1,1,100,0,false⟩,⟨2,1,102,0,false⟩,⟨3,2,110,0,false⟩,⟨4,3,120,0,false⟩,⟨5,4,50,0,false⟩]
    5000 [⟨1,10000,50,1,true,false⟩,⟨2,10200,2500,51,false,false⟩,⟨3,11000,500,11,true,false⟩,⟨4,12000,125,3,true,false⟩,⟨5,5000,100,1,true,true⟩] = true := by decide +kernel

theorem verify_adjusted_tie : agrees 50 10
    [⟨31,7,90,35,false⟩,⟨3,19,100,35,true⟩,⟨19,3,130,6,false⟩]
    9000 [⟨31,9000,85,1,true,true⟩,⟨3,9000,85,1,true,true⟩,⟨19,13000,528,13,true,false⟩] = true := by decide +kernel

theorem verify_all_tie : agrees 30 20
    [⟨4,1,1,70,false⟩,⟨3,3,1,70,false⟩,⟨1,1,1,70,false⟩,⟨2,2,1,70,false⟩]
    100 [⟨4,100,100,1,true,true⟩,⟨3,100,100,1,true,true⟩,⟨1,100,100,1,true,true⟩,⟨2,100,100,1,true,true⟩] = true := by decide +kernel

theorem verify_three_way_brand_tie : agrees 50 15
    [⟨1,1,100,35,false⟩,⟨2,1,125,44,false⟩,⟨3,1,150,50,false⟩,⟨4,2,90,20,false⟩,⟨5,3,120,20,false⟩]
    9000 [⟨1,10000,80,1,true,true⟩,⟨2,12500,80,1,true,true⟩,⟨3,15000,80,1,true,true⟩,⟨4,9000,70,1,true,false⟩,⟨5,12000,115,2,true,false⟩] = true := by decide +kernel

theorem verify_tied_below_global : agrees 50 10
    [⟨1,1,100,35,false⟩,⟨2,1,125,44,false⟩,⟨3,2,110,20,false⟩,⟨4,3,120,20,false⟩,⟨5,4,90,35,false⟩]
    9000 [⟨1,10000,80,1,true,false⟩,⟨2,12500,80,1,true,false⟩,⟨3,11000,670,11,true,false⟩,⟨4,12000,115,2,true,false⟩,⟨5,9000,85,1,true,true⟩] = true := by decide +kernel

theorem verify_all_sme_d10 : agrees 50 10
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,110,22,true⟩]
    9000 [⟨1,9000,85,1,true,true⟩,⟨2,11250,84,1,true,false⟩,⟨3,9900,742,11,true,false⟩] = true := by decide +kernel

theorem verify_all_sme_d20 : agrees 50 20
    [⟨1,1,100,35,true⟩,⟨2,2,125,44,true⟩,⟨3,3,110,22,true⟩]
    8000 [⟨1,8000,85,1,true,true⟩,⟨2,10000,84,1,true,false⟩,⟨3,8800,742,11,true,false⟩] = true := by decide +kernel

theorem verify_policy_permuted : agrees 50 19
    [⟨3,3,110,22,true⟩,⟨2,2,125,44,false⟩,⟨1,1,100,35,false⟩]
    8910 [⟨3,8910,72,1,true,false⟩,⟨2,12500,1991,25,true,true⟩,⟨1,10000,1591,20,true,false⟩] = true := by decide +kernel

theorem verify_policy_scaled : agrees 50 19
    [⟨1,1,10000300,35,false⟩,⟨2,2,12500375,44,false⟩,⟨3,3,11000330,22,true⟩]
    891026730 [⟨1,1000030000,1591,20,true,false⟩,⟨2,1250037500,1991,25,true,true⟩,⟨3,891026730,72,1,true,false⟩] = true := by decide +kernel

theorem verify_own_price_before : agrees 50 15
    [⟨1,1,100,35,false⟩,⟨2,1,125,44,false⟩,⟨3,2,110,20,false⟩,⟨4,3,120,20,false⟩]
    10000 [⟨1,10000,85,1,true,true⟩,⟨2,12500,84,1,false,false⟩,⟨3,11000,720,11,true,false⟩,⟨4,12000,185,3,true,false⟩] = true := by decide +kernel

theorem verify_own_price_after : agrees 50 15
    [⟨1,1,80,35,false⟩,⟨2,1,125,44,false⟩,⟨3,2,110,20,false⟩,⟨4,3,120,20,false⟩]
    8000 [⟨1,8000,85,1,true,true⟩,⟨2,12500,76,1,false,false⟩,⟨3,11000,620,11,true,false⟩,⟨4,12000,160,3,true,false⟩] = true := by decide +kernel

theorem verify_tie_break_by_entry : agrees 50 10
    [⟨1,1,100,34,false⟩,⟨2,1,125,44,false⟩,⟨3,2,110,20,false⟩,⟨4,3,120,20,false⟩]
    10000 [⟨1,10000,84,1,true,true⟩,⟨2,12500,84,1,true,true⟩,⟨3,11000,720,11,true,false⟩,⟨4,12000,185,3,true,false⟩] = true := by decide +kernel

theorem verify_tie_break_after_entry : agrees 50 10
    [⟨1,1,100,34,false⟩,⟨2,1,125,44,false⟩,⟨3,2,110,20,false⟩,⟨4,3,120,20,false⟩,⟨5,4,99,20,false⟩]
    9900 [⟨1,10000,167,2,false,false⟩,⟨2,12500,418,5,true,true⟩,⟨3,11000,65,1,true,false⟩,⟨4,12000,245,4,true,false⟩,⟨5,9900,70,1,true,false⟩] = true := by decide +kernel

end RuleGauge.Replay
