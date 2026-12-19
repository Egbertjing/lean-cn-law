# Would any proof fail if one deduction amount or month limit were wrong?

See the [Interim Measures on special additional deductions](https://www.gov.cn/zhengce/zhengceku/2018-12/22/content_5351181.htm) (Guo Fa [2018] No. 41, effective 1 January 2019), Articles 8, 11, 14, 17 and 20, and the [notice raising the standards](https://www.gov.cn/zhengce/zhengceku/202308/content_6901207.htm) (Guo Fa [2023] No. 13, effective 1 January 2023), items 1 to 3. The [existing model](../../../../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L45-L109) is unchanged.

Changing the model one place at a time left 50 edits that passed every proof in the module and its direct dependents. All 50 are in the special additional deductions. Setting the CNY 1,500 rent standard to zero, for example, broke no theorem. The theorems below state the expected amounts from the source texts and reject each of the 50 edits.

Single edits do not show whether an item is dropped when several are claimed together. `total_of_valid` proves, for every valid claim, that the total is exactly the sum of the statutory amounts, whatever the combination.

| [Lean theorem](../../../../CnLaw/Examples/IncomeTaxSpecialDeductions.lean) | What it checks |
|---|---|
| `rent_by_month` | Monthly rent standards of CNY 1,500, 1,100 and 800, for any number of months, with no increase after twelve. |
| `degree_and_loan_by_month` | CNY 400 per month for degree education and CNY 1,000 per month for first-home loan interest, up to twelve months. |
| `certificate_fixed`, `medical_actual_up_to_limit` | A fixed CNY 3,600 for a vocational certificate. Medical costs above CNY 15,000 are deducted as incurred, up to CNY 80,000. |
| `elderly_by_month`, `elderly_month_cap` | CNY 3,000 per month for an only child. Other children use their share, at most CNY 1,500 per month. |
| `valid_iff` | A claim passes exactly when every month count is at most twelve, the elderly-care amount meets the standard, and loan interest and rent are not both claimed. |
| `total_of_valid` | The total of any valid claim equals the sum of separately stated amounts, including CNY 2,000 per month for each infant or child (CNY 1,000 when parents split it equally). |
| `certificate_with_rent` | A vocational certificate plus one month of CNY 800 rent gives CNY 4,400. |
| `combined_example` | Claiming every item except rent gives CNY 172,400. Adding one month of rent is rejected, and removing the loan makes it valid. |

**Limits.** This checks arithmetic for one taxpayer in one tax year. Eligibility, city tier and cumulative months across years are inputs. Article 20 also covers the spouse, but the model has one taxpayer and cannot detect spouses claiming separately. Article 15 lets spouses each deduct 50% for homes bought before marriage, while the model fixes loan interest at CNY 1,000 per month and cannot express that case. Both are limits of the existing model and are not extended here.

Run `lake build CnLaw.Examples.IncomeTaxSpecialDeductions` from the repository root.
