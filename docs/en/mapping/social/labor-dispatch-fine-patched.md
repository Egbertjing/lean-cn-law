## Drafting Patch for the Fine Cliff in Unlicensed Labor Dispatch

Article 92(1) of the [Labor Contract Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) (2012 amendment effective July 1, 2013) splits penalties by whether there are unlawful gains: with no gains, a fine of up to CNY 50,000 may be imposed; with gains, an additional fine of one to five times the gains is imposed. [`LaborDispatchFine`](../../../../CnLaw/Semantics/Social/LaborContract/LaborDispatchFine.lean) proves that this split inverts the fine ceiling on the whole interval `g ∈ (0, CNY 10,000)` (`ceiling_lower_iff`: for `0 < g < 1,000,000` fen, the ceiling `5g < 5,000,000` fen).

This module, [`LaborDispatchFinePatched`](../../../../CnLaw/Semantics/Social/LaborContract/LaborDispatchFinePatched.lean), proposes a candidate statutory patch (counterfactual comparison, not current law; adoption and classification remain for legal review). Following the mature "no gains or gains below X" bridging structure of Commercial Bank Law art. 73(2), Banking Supervision Law arts. 44, 45, Insurance Law arts. 158–160 and 173(2), and Securities Investment Fund Law art. 119, the candidate text is:

> Whoever violates this Law by operating a labor dispatch business without a license shall be ordered by the labor administration authority to cease the violation and shall have the unlawful gains confiscated; where the unlawful gains are CNY 10,000 or more, an additional fine of one to five times the unlawful gains shall be imposed; where there are no unlawful gains or the unlawful gains are below CNY 10,000, a fine of up to CNY 50,000 may be imposed.

The patch only merges "unlawful gains below CNY 10,000" into the fixed-tier condition; the rest of the text is untouched. Two boundaries are stated honestly:

1. **Confiscation unchanged**: unlawful gains are always confiscated (including below CNY 10,000); `patched_confiscation_preserved` proves universally that the confiscated amount equals the gains;
2. **Discretion boundary**: the fixed tier inherits the "may be imposed" discretion of the original zero-gain tier; small positive gains move from the mandatory multiplier tier into the discretionary fixed tier — an inherent consequence of the bridging structure (financial-law precedents usually make that tier mandatory with a floor; this patch keeps the Labor Contract Law's original "may be imposed"). Whether to accept this is left to the legislator and legal review.

Amounts are in fen.

| Theorem | Claim |
|---|---|
| `patched_confiscation_preserved` | Any positive unlawful gains are confiscated in full (conservation) |
| `patched_confiscation_matches_original` | Patch and original confiscate the same amount for the same gains |
| `patched_ceiling_floor` | Under the patch, no fine ceiling falls below CNY 50,000 |
| `patched_eliminates_cliff` | No gains make the ceiling lower than the zero-gain band |
| `patched_restores_inverted_interval` | The whole inverted interval is restored to the CNY 50,000 ceiling |
| `patched_ceiling_monotone` | The fine ceiling is monotone non-decreasing in gains |
| `patched_ceiling_flat_through_threshold` | Every gain not exceeding the threshold has ceiling exactly CNY 50,000 (seamless join at the threshold) |
| `patched_ceiling_differs_iff` | Patch and original ceilings differ exactly on `(0, 1,000,000)` fen |
| `patched_proportional_construct` | At or above the threshold the full construction is always `proportional g (5·g) g` (mandatory minimum g, ceiling 5g, confiscation g) |
| `patched_minimum_above_threshold` | At or above the threshold the mandatory minimum fine equals the gains g, never 0 |
| `patched_small_gain_construct` | Positive small gains always construct `smallGainDiscretionary 5_000_000 g` (may be zero, ceiling CNY 50,000, confiscation g) |
| `patched_minimum_small_gain` | Positive small gains may be fined zero; the mandatory minimum is 0 |
| `patched_acceptance` | Worked examples: 1 fen of gains gives original ceiling 5 fen, patched CNY 50,000 with 1 fen confiscated; boundary checks at exactly CNY 10,000 and CNY 20,000 |
