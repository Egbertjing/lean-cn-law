## 劳务派遣非法经营罚款断崖的修法补丁

[《劳动合同法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html)（2012 年修正，修正决定自 2013 年 7 月 1 日起施行）第 92 条第 1 款以「有无违法所得」分档：无违法所得可处 5 万元以下罚款，有违法所得并处违法所得一倍以上五倍以下罚款。[`LaborDispatchFine`](../../../CnLaw/Semantics/Social/LaborContract/LaborDispatchFine.lean) 已证该分档在违法所得 `g ∈ (0, 1 万元)` 全区间发生罚款上限倒挂（`ceiling_lower_iff`：`0 < g < 1,000,000` 分时上限 `5g < 5,000,000` 分）。

本模块 [`LaborDispatchFinePatched`](../../../CnLaw/Semantics/Social/LaborContract/LaborDispatchFinePatched.lean) 按现行法成熟立法例给出候选修法补丁（反事实对照，非现行法；是否采纳与立法定性留待法学复核）。对照《商业银行法》第 73 条第 2 款、《银行业监督管理法》第 44、45 条、《保险法》第 158–160 条、第 173 条第 2 款、《证券投资基金法》第 119 条等的「不足 X 万元」桥接结构，候选条文为：

> 违反本法规定，未经许可，擅自经营劳务派遣业务的，由劳动行政部门责令停止违法行为，没收违法所得，违法所得一万元以上的，并处违法所得一倍以上五倍以下的罚款；没有违法所得或者违法所得不足一万元的，可以处五万元以下的罚款。

补丁只把「违法所得不足一万元」并入定额档条件，其余原文不动。两点边界如实说明：

1. **没收构造不变**：有违法所得一律没收（含不足一万元），由 `patched_confiscation_preserved` 全称证成没收额恒等于违法所得；
2. **裁量边界**：定额档的「可以处」性质承袭原条文无违法所得档；小额违法所得由强制倍比档转入可以处定额档，是「不足 X 万元」桥接结构的固有后果（现行金融法立法例中该档多为强制「处」并带下限，本补丁按《劳动合同法》原文保留「可以处」），是否接受留待立法者与法学复核。

金额单位一律为分。

| 定理 | 结论 |
|---|---|
| `patched_confiscation_preserved` | 任意正违法所得的没收额恒等于其全额（没收守恒） |
| `patched_confiscation_matches_original` | 补丁与原条文对同一正违法所得的没收额相同 |
| `patched_ceiling_floor` | 补丁后任意违法所得罚款上限不低于 5 万元 |
| `patched_eliminates_cliff` | 不存在违法所得使上限低于无违法所得档 |
| `patched_restores_inverted_interval` | 原倒挂区间全部恢复至 5 万元上限 |
| `patched_ceiling_monotone` | 罚款上限对违法所得单调不减 |
| `patched_ceiling_flat_through_threshold` | 不超过阈值的一切违法所得罚款上限恒为 5 万元（临界无缝衔接） |
| `patched_ceiling_differs_iff` | 补丁与原条文上限仅在 `(0, 100 万分)` 上不同 |
| `patched_proportional_construct` | 阈值及以上的完整构造恒为倍比档 `proportional g (5·g) g`（强制并处最低 g、上限 5g、没收 g） |
| `patched_minimum_above_threshold` | 阈值及以上强制最低罚款额恰为违法所得 g，不为 0 |
| `patched_small_gain_construct` | 正小额的完整构造为裁量档 `smallGainDiscretionary 5_000_000 g`（可零罚、上限 5 万元、没收 g） |
| `patched_minimum_small_gain` | 正小额裁量档可零罚，强制最低额为 0 |
| `patched_acceptance` | 对照算例：1 分所得原上限 5 分、补丁后 5 万元且没收 1 分；恰 1 万元与 2 万元临界核验 |
