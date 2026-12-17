import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国长江保护法》岸线、水域活动与生态调度
2020-12-26 通过，2021-03-01 施行。生态环境部公布文本
https://www.mee.gov.cn/ywgz/fgbz/fl/202012/t20201227_814985.shtml

第26至28条分别核对建设、航行和采砂。第30、31条区分计划与实际下泄。
第51条单查货物，第53、86条联查禁捕与罚款。每次核同一行为、地点和时点。
三值只回答命名的条件，否定不推出许可。相冲突的证据在对应事实处记未定。
-/

namespace CnLaw.Semantics.YangtzeRiver.Controls
open CnLaw CnLaw.Organization

/-- 第26条第2款的工程行为，不沿用尾矿库的改建规则。 -/
@[legal_model, legal_action] inductive Work where
  | build | expand
  deriving DecidableEq

@[legal_model] def works : LegalModel (List Work) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 26 "2"
       "禁止在长江干支流岸线一公里范围内新建、扩建化工园区和化工项目。"
     methods := [.literal]
     conclusion := "分别查新建与扩建，不把单纯改建列入。"
     scopeNote := "仅第2款的行为范围。" }, [.build, .expand]⟩

@[legal_model] def worksMap : LegalModel.EnumerationMapping works where
  entries := [("新建", [.build]), ("扩建", [.expand])]

@[legal_model] def workActions : LegalModel (Work → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := works.reading.source
     methods := [.literal]
     conclusion := "新建是设立，扩建是改变既有设施。"
     scopeNote := "仅归类，不将一切改变当作扩建。" },
   fun | .build => [.establish] | .expand => [.change]⟩

/-- 园区与项目各自足以满足对象要件。 -/
@[legal_model, legal_non_action] inductive Facility where
  | park | project
  deriving DecidableEq

@[legal_model] def facilities : LegalModel (List Facility) :=
  ⟨{ source := works.reading.source
     methods := [.literal]
     conclusion := "两类化工建设对象均受限制。"
     scopeNote := "不限于园区内项目。" }, [.park, .project]⟩

@[legal_model] def facilitiesMap : LegalModel.EnumerationMapping facilities where
  entries := [("化工园区", [.park]), ("化工项目", [.project])]

/-- 对每个行为与对象组合分别取证，避免将园区改建与非化工项目新建拼成违法行为。 -/
@[legal_model] def chemical :
    LegalModel (Option (Nat × {d : Nat // 0 < d}) → (Work → Facility → FactStatus) → FactStatus) :=
  ⟨{ source := works.reading.source
     methods := [.literal]
     conclusion := "干流或支流岸线一公里内任一受限组合即命中，范围内含本数。"
     scopeNote := "支流不限重要支流。只核禁令，测量基准由外部确定。"
     assumptions := ["最近适用岸线距离用非负有理数米表示，不取整。"]
     externalFacts := ["距离分子和正分母、每一行为与对象组合的认定。"] },
   fun distance occurs =>
     let near : FactStatus := match distance with
       | none => .undetermined
       | some (n, d) => .ofBool (decide (n ≤ 1000 * d.val))
     near.and (works.expected.foldr (fun w rest =>
       (facilities.expected.foldr (fun f acc => (occurs w f).or acc) .negated).or rest) .negated)⟩

theorem chemical_iff (n d : Nat) (hd : 0 < d) (e : Work → Facility → FactStatus) :
    chemical.expected (some (n, ⟨d, hd⟩)) e = .established ↔
      n ≤ 1000 * d ∧ (∃ w f, e w f = .established) := by
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  have ex (p : Work → Prop) : (∃ w, p w) ↔ p .build ∨ p .expand := by
    constructor
    · rintro ⟨w, h⟩
      cases w <;> simp [h]
    · rintro (h | h)
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
  have obj (p : Facility → Prop) : (∃ f, p f) ↔ p .park ∨ p .project := by
    constructor
    · rintro ⟨f, h⟩
      cases f <;> simp [h]
    · rintro (h | h)
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
  by_cases h : n ≤ 1000 * d <;>
    simp [chemical, works, facilities, FactStatus.and_eq_established_iff, disj, ex, obj,
      h, FactStatus.ofBool]

theorem distance_edges (d : Nat) (hd : 0 < d) (e : Work → Facility → FactStatus)
    (hit : ∃ w f, e w f = .established) :
    chemical.expected (some (999 * d, ⟨d, hd⟩)) e = .established ∧
    chemical.expected (some (1000 * d, ⟨d, hd⟩)) e = .established ∧
    chemical.expected (some (1001 * d, ⟨d, hd⟩)) e = .negated ∧
    chemical.expected none e = .undetermined := by
  have h := (chemical_iff 0 d hd e).2 ⟨Nat.zero_le _, hit⟩
  simp [chemical, FactStatus.ofBool, FactStatus.established_and] at h
  refine ⟨(chemical_iff ..).2 ⟨by omega, hit⟩, (chemical_iff ..).2 ⟨by omega, hit⟩, ?_, ?_⟩
  · simp [chemical, show ¬ 1001 * d ≤ 1000 * d by omega, FactStatus.ofBool, FactStatus.and]
  · simp [chemical, h, FactStatus.and]

theorem missing_distance (e : Work → Facility → FactStatus) :
    chemical.expected none e = .negated ↔ ∀ w f, e w f = .negated := by
  have h (x : FactStatus) : FactStatus.undetermined.and x = .negated ↔ x = .negated := by
    cases x <;> decide
  simp [chemical, works, facilities, h, FactStatus.or_eq_negated_iff]
  constructor
  · intro a w f
    cases w <;> cases f <;> simp_all
  · intro a
    simp [a]

/-- 对实际船舶航行，分别输出禁航区内欠缺必要依据、满足依据却欠缺减扰措施。 -/
@[legal_model] def navigation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 27 "2"
       "禁止船舶在划定的禁止航行区域内航行。因国家发展战略和国计民生需要，在水生生物重要栖息地禁止航行区域内航行的，应当由国务院交通运输主管部门商国务院农业农村主管部门同意，并应当采取必要措施，减少对重要水生生物的干扰。"
     methods := [.literal]
     conclusion := "禁航区内须有法定需要和法定同意。两者具备仍须减扰。"
     scopeNote := "限本条划定的栖息地禁航区，不判断限制航行区或处罚。"
     externalFacts := ["区域、法定需要整体、国务院交通运输主管部门商国务院农业农村主管部门同意、必要减扰措施。"] },
   fun zone need consent measures =>
     let basis := need.and consent
     (zone.and basis.not, (zone.and basis).and measures.not)⟩

theorem navigation_basis (z n c m : FactStatus) :
    (navigation.expected z n c m).1 = .established ↔
      z = .established ∧ (n = .negated ∨ c = .negated) := by
  cases z <;> cases n <;> cases c <;> cases m <;> decide

theorem mitigation_survives (m : FactStatus) :
    navigation.expected .established .established .established m = (.negated, m.not) := by
  cases m <;> decide

/-- 对同一次长江流域河道采砂，只认有管辖权机关依法给出的许可。 -/
@[legal_model] def sandPermit : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 28 "1"
       "长江流域河道采砂应当依法取得国务院水行政主管部门有关流域管理机构或者县级以上地方人民政府水行政主管部门的许可。"
     methods := [.literal]
     conclusion := "依法取得任一路径的许可满足许可要件。"
     scopeNote := "不授予申请人任选机关的权利。"
     externalFacts := ["流域管理机构许可、县级以上地方水行政主管部门许可，各自依法核定。"] },
   fun basin localPermit => basin.or localPermit⟩

@[legal_model] def sand :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 28 "2"
       "禁止在长江流域禁止采砂区和禁止采砂期从事采砂活动。"
     methods := [.literal, .systematic]
     conclusion := "区与期分别限制地点和时间。许可取得与时空禁止分别输出，持证不能消除禁令。"
     scopeNote := "只核许可取得和时空限制，不认定许可证覆盖此次作业或决定吊销。"
     supporting := [⟨sandPermit.reading.source, .relatedProvision, "同条第1款规定许可路径。"⟩]
     externalFacts := ["取得许可的两条路径、本次作业地点和时间是否分别落入依法划定的范围。"] },
   fun b l zone period => (sandPermit.expected b l, zone.or period)⟩

theorem sand_checks (b l z t : FactStatus) :
    (sand.expected b l z t).1 = .established ∧ (sand.expected b l z t).2 = .negated ↔
      (b = .established ∨ l = .established) ∧ z = .negated ∧ t = .negated := by
  simp [sand, sandPermit, FactStatus.or_eq_negated_iff]
  cases b <;> cases l <;> simp [FactStatus.or]

example (b l : FactStatus) :
    (sand.expected b l .established .negated).2 = .established ∧
    (sand.expected b l .negated .established).2 = .established ∧
    (sand.expected b l .undetermined .negated).2 = .undetermined := by exact ⟨rfl, rfl, rfl⟩

/-- 同一跨省方案的制定程序与实施前批准。后补批准不计入先前的批准事实。 -/
@[legal_model] def allocation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 30 "1"
       "国务院水行政主管部门有关流域管理机构商长江流域省级人民政府依法制定跨省河流水量分配方案，报国务院或者国务院授权的部门批准后实施。制定长江流域跨省河流水量分配方案应当征求国务院有关部门的意见。"
     methods := [.literal]
     conclusion := "商省级政府与征求有关部门意见均须履行，实施前两种法定批准途径满足其一。"
     scopeNote := "只核流域管理机构制定的跨省方案，不把征求意见提升为一致同意。"
     externalFacts := ["商省级人民政府、征求国务院有关部门意见、实施前国务院批准、实施前获授权部门批准。"] },
   fun consulted sought council delegated => (consulted.and sought).and (council.or delegated)⟩

theorem allocation_iff (p o c d : FactStatus) :
    allocation.expected p o c d = .established ↔
      (p = .established ∧ o = .established) ∧ (c = .established ∨ d = .established) := by
  simp [allocation, FactStatus.and_eq_established_iff]
  cases c <;> cases d <;> simp [FactStatus.or]

@[legal_model] def annualBasis : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 30 "2"
       "依据批准的水量分配方案，编制年度水量分配方案和调度计划"
     methods := [.literal]
     conclusion := "年度调度计划所依据的方案须已批准，且计划确以该方案为据。"
     scopeNote := "只查调度计划的依据，不从制定程序瑕疵自动推断批准无效。"
     externalFacts := ["编制时方案已获法定批准、实际据此编制。"] },
   fun approved based => approved.and based⟩

@[legal_model] def annualDispatch :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 31 "2"
       "国务院水行政主管部门有关流域管理机构应当将生态水量纳入年度水量调度计划"
     methods := [.literal, .systematic]
     conclusion := "流域管理机构的年度计划须有已批准的方案依据并纳入生态水量。"
     scopeNote := "只核这两项，不推定已保障实际流量。"
     supporting := [⟨annualBasis.reading.source, .relatedProvision, "第30条第2款确定编制依据。"⟩]
     externalFacts := ["编制时方案已批准、计划以此为据、纳入生态水量。"] },
   fun approved based included => (annualBasis.expected approved based).and included⟩

theorem plan_basis (a b : FactStatus) :
    annualBasis.expected a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem annual_conditions (a b i : FactStatus) :
    annualDispatch.expected a b i = .established ↔
      (a = .established ∧ b = .established) ∧ i = .established := by
  simp [annualDispatch, annualBasis, FactStatus.and_eq_established_iff]

/-- 对已核为本款工程的对象，分别查日常调度制度和提出整改措施并监督实施的触发事实。 -/
@[legal_model] def releaseCheck :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 31 "3"
       "应当将生态用水调度纳入日常运行调度规程，建立常规生态调度机制，保证河湖生态流量；其下泄流量不符合生态流量泄放要求的，由县级以上人民政府水行政主管部门提出整改措施并监督实施。"
     methods := [.literal]
     conclusion := "规程纳入和常规机制并查。下泄不合要求独立触发整改监督。"
     scopeNote := "限第3款所指工程，不设统一流量值，不推断整改完成。"
     externalFacts := ["规程纳入、机制建立、下泄是否符合适用泄放要求。"] },
   fun routine mechanism meets => (routine.and mechanism, meets.not)⟩

theorem correction_independent (r m f : FactStatus) :
    ((releaseCheck.expected r m f).1 = .established ↔ r = .established ∧ m = .established) ∧
    ((releaseCheck.expected r m f).2 = .established ↔ f = .negated) := by
  cases r <;> cases m <;> cases f <;> decide

example : releaseCheck.expected .established .established .undetermined =
    (.established, .undetermined) := by decide

/-- 同一船次可以装载多种货物，逐类查是否载有禁运品。 -/
@[legal_model, legal_non_action] inductive Cargo where
  | highlyToxic | otherBanned
  deriving DecidableEq

@[legal_model] def cargoes : LegalModel (List Cargo) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 51 "2"
       "禁止在长江流域水上运输剧毒化学品和国家规定禁止通过内河运输的其他危险化学品。"
     methods := [.literal]
     conclusion := "剧毒化学品单列，其他危险化学品须属国家规定内河禁运者。"
     scopeNote := "不自行编制品名目录。" }, [.highlyToxic, .otherBanned]⟩

@[legal_model] def cargoesMap : LegalModel.EnumerationMapping cargoes where
  entries := [("剧毒化学品", [.highlyToxic]), ("国家规定禁止通过内河运输的其他危险化学品", [.otherBanned])]

@[legal_model] def transport : LegalModel (FactStatus → (Cargo → FactStatus) → FactStatus) :=
  ⟨{ source := cargoes.reading.source
     methods := [.literal]
     conclusion := "流域内水运任一禁运品即命中。"
     scopeNote := "禁航区通行依据不能解除本款禁运。"
     externalFacts := ["是否为流域内水运、货物分类及适用的国家禁运规定。"] },
   fun water carries => water.and (cargoes.expected.foldr
     (fun k acc => (carries k).or acc) .negated)⟩

theorem cargo_iff (w : FactStatus) (c : Cargo → FactStatus) :
    transport.expected w c = .established ↔ w = .established ∧
      (c .highlyToxic = .established ∨ c .otherBanned = .established) := by
  simp [transport, cargoes, FactStatus.and_eq_established_iff]
  cases c .highlyToxic <;> cases c .otherBanned <;> simp [FactStatus.or]

example (other : FactStatus) :
    navigation.expected .established .established .established .established =
      (.negated, .negated) ∧
    transport.expected .established (fun | .highlyToxic => .established
                                         | .otherBanned => other) = .established := by
  exact ⟨rfl, rfl⟩

/-- 第53条列名水域。其他依法核定的重点水域另取证。 -/
@[legal_model, legal_non_action] inductive Water where
  | main | importantTributary | largeConnectedLake | designatedEstuary
  deriving DecidableEq

@[legal_model] def waters : LegalModel (List Water) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 53 "1"
       "在国家规定的期限内，长江干流和重要支流、大型通江湖泊、长江河口规定区域等重点水域全面禁止天然渔业资源的生产性捕捞。"
     methods := [.literal]
     conclusion := "逐类识别列名水域，河口仅取规定区域。"
     scopeNote := "等字不据以认定任意其他水域。" },
   [.main, .importantTributary, .largeConnectedLake, .designatedEstuary]⟩

@[legal_model] def watersMap : LegalModel.EnumerationMapping waters where
  entries := [("长江干流", [.main]), ("重要支流", [.importantTributary]),
              ("大型通江湖泊", [.largeConnectedLake]), ("长江河口规定区域", [.designatedEstuary])]

@[legal_model] def keyWater : LegalModel ((Water → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := waters.reading.source
     methods := [.literal]
     conclusion := "任一列名水域或另有依据的其他重点水域即可。"
     scopeNote := "仅核地点，不自动推定禁捕期间。"
     externalFacts := ["逐类空间归属、其他重点水域的认定。"] },
   fun inside other => waters.expected.foldr (fun k acc => (inside k).or acc) other⟩

theorem water_scope (i : Water → FactStatus) (o : FactStatus) :
    keyWater.expected i o = .negated ↔
      (∀ w, i w = .negated) ∧ o = .negated := by
  simp [keyWater, waters, FactStatus.or_eq_negated_iff]
  constructor
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨fun w => by cases w <;> assumption, e⟩
  · exact fun ⟨h, e⟩ => ⟨h _, h _, h _, h _, e⟩

/-- 同一次捕捞。重点水域值可由 keyWater 求出，期间须针对该地点核实。 -/
@[legal_model] def fishing :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 53 "1"
       "在长江流域水生生物保护区全面禁止生产性捕捞；在国家规定的期限内，长江干流和重要支流、大型通江湖泊、长江河口规定区域等重点水域全面禁止天然渔业资源的生产性捕捞。"
     methods := [.literal]
     conclusion := "两路均须生产性捕捞。保护区一路不附后一路的期限与天然资源条件。"
     scopeNote := "不计算地方起止日，不排除另有禁限捕依据。"
     externalFacts := ["生产性、保护区、重点水域、处于国家规定期间、对象属天然渔业资源。"] },
   fun productive reserve key period natural =>
     productive.and (reserve.or ((key.and period).and natural))⟩

theorem fishing_iff (p r k t n : FactStatus) :
    fishing.expected p r k t n = .established ↔
      p = .established ∧ (r = .established ∨
        ((k = .established ∧ t = .established) ∧ n = .established)) := by
  have h (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp [fishing, FactStatus.and_eq_established_iff, h]

theorem reserve_controls (k t n : FactStatus) :
    fishing.expected .established .established k t n = .established := by
  rfl

theorem period_controls (t : FactStatus) :
    fishing.expected .established .negated .established t .established = t := by
  cases t <;> decide

/-- 第86条第1款点名的捕捞方式。“等”所涉其他方式与其他严重情节另核。 -/
@[legal_model, legal_action] inductive FishingMethod where
  | electric | poison | explosive
  deriving DecidableEq

@[legal_model] def methodsListed : LegalModel (List FishingMethod) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 86 "1"
       "采取电鱼、毒鱼、炸鱼等方式捕捞，或者有其他严重情节的，并处五万元以上五十万元以下罚款。"
     methods := [.literal]
     conclusion := "三个列名方式各自足以满足加重条件，不要求同时具备其他严重情节。"
     scopeNote := "只列明文例示，不封闭其他加重事由。" },
   [.electric, .poison, .explosive]⟩

@[legal_model] def methodsMap : LegalModel.EnumerationMapping methodsListed where
  entries := [("电鱼", [.electric]), ("毒鱼", [.poison]), ("炸鱼", [.explosive])]

@[legal_model] def methodActions :
    LegalModel (FishingMethod → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := methodsListed.reading.source
     methods := [.literal]
     conclusion := "各项均是实施捕捞行为的方式。"
     scopeNote := "共享动作只标识实施行为，保留本款方式区分。" }, fun _ => [.conduct]⟩

@[legal_model] def aggravated :
    LegalModel ((FishingMethod → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := methodsListed.reading.source
     methods := [.literal]
     conclusion := "列举方式与其余法定加重事由是择一关系。"
     scopeNote := "只判断加重事实，仍须另查禁捕。"
     externalFacts := ["各列举方式是否使用、是否有其他同类方式或其他严重情节。"] },
   fun used other => methodsListed.expected.foldr (fun k acc => (used k).or acc) other⟩

/-- 同一生产性捕捞的罚款金额筛查。严重事实包括列明方式、同类方式和其他严重情节。 -/
@[legal_model] def fishingFine : LegalModel (FactStatus → FactStatus → Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_019", "2020-12-26"⟩ 86 "1"
       "违反本法规定，在长江流域水生生物保护区内从事生产性捕捞，或者在长江干流和重要支流、大型通江湖泊、长江河口规定区域等重点水域禁捕期间从事天然渔业资源的生产性捕捞的，由县级以上人民政府农业农村主管部门没收渔获物、违法所得以及用于违法活动的渔船、渔具和其他工具，并处一万元以上五万元以下罚款；采取电鱼、毒鱼、炸鱼等方式捕捞，或者有其他严重情节的，并处五万元以上五十万元以下罚款。"
     methods := [.literal, .systematic]
     conclusion := "须命中禁捕。一般与加重档以上以下均含本数，严重性未核时仅两档一致的金额判断可确定。"
     scopeNote := "只核拟罚金额是否落入适用区间，不决定档次、没收、裁量或第2款流通责任。"
     supporting := [⟨fishing.reading.source, .relatedProvision, "第53条第1款的两条禁捕路径。"⟩]
     externalFacts := ["同一行为的禁捕判断、法定加重条件整体（可由 aggravated 求得）、拟罚金额（分）。"] },
   fun banned serious fen =>
     let ordinary := FactStatus.ofBool (decide (1000000 ≤ fen ∧ fen ≤ 5000000))
     let higher := FactStatus.ofBool (decide (5000000 ≤ fen ∧ fen ≤ 50000000))
     banned.and (match serious with
       | .established => higher
       | .negated => ordinary
       | .undetermined => if ordinary = higher then ordinary else .undetermined)⟩

theorem fine_bands (b : FactStatus) (x : Nat) :
    (fishingFine.expected b .negated x = .established ↔
      b = .established ∧ 1000000 ≤ x ∧ x ≤ 5000000) ∧
    (fishingFine.expected b .established x = .established ↔
      b = .established ∧ 5000000 ≤ x ∧ x ≤ 50000000) := by
  simp [fishingFine, FactStatus.and_eq_established_iff, FactStatus.ofBool]
  split <;> split <;> simp_all

theorem common_endpoint (p r k t n s : FactStatus) :
    fishingFine.expected (fishing.expected p r k t n) s 5000000 =
      fishing.expected p r k t n := by
  cases s <;> exact FactStatus.and_established _

theorem unknown_severity (x : Nat) :
    fishingFine.expected .established .undetermined x =
      if x < 1000000 ∨ 50000000 < x then .negated
      else if x = 5000000 then .established else .undetermined := by
  by_cases a : 1000000 ≤ x ∧ x ≤ 5000000 <;>
    by_cases h : 5000000 ≤ x ∧ x ≤ 50000000 <;>
    simp only [fishingFine, a, h, decide_false, FactStatus.established_and] <;> simp [FactStatus.ofBool] <;>
    split <;> first | rfl | omega | split <;> first | rfl | omega

/-- 列名方式或其他严重情节可独立改变两档交界后一分的结果。 -/
theorem higher_only (u : FishingMethod → FactStatus) (o : FactStatus) :
    fishingFine.expected .established (aggravated.expected u o) 5000001 = .established ↔
      u .electric = .established ∨ u .poison = .established ∨
        u .explosive = .established ∨ o = .established := by
  have h (s : FactStatus) : fishingFine.expected .established s 5000001 = s := by
    cases s <;> decide
  have disj (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  rw [h]
  simp [aggravated, methodsListed, disj]

theorem fine_edges (b : FactStatus) :
    fishingFine.expected b .negated 999999 = .negated ∧
    fishingFine.expected b .negated 1000000 = b ∧
    fishingFine.expected b .negated 1000001 = b ∧
    fishingFine.expected b .negated 4999999 = b ∧
    fishingFine.expected b .established 4999999 = .negated ∧
    fishingFine.expected b .negated 5000001 = .negated ∧
    fishingFine.expected b .established 5000001 = b ∧
    fishingFine.expected b .established 49999999 = b ∧
    fishingFine.expected b .established 50000000 = b ∧
    fishingFine.expected b .established 50000001 = .negated := by
  cases b <;> decide

example : fishingFine.expected
    (fishing.expected .established .negated .established .undetermined .established)
    .negated 5000000 = .undetermined := by decide

-- 法源定位回归。相邻条款的数值不参与运算，单验计算结果不能发现错引。
example :
    [works.reading.source, navigation.reading.source, sandPermit.reading.source,
     sand.reading.source, allocation.reading.source, annualBasis.reading.source,
     annualDispatch.reading.source, releaseCheck.reading.source, cargoes.reading.source,
     waters.reading.source, fishing.reading.source, methodsListed.reading.source,
     fishingFine.reading.source].map (fun s => (s.provision.article, s.provision.paragraph)) =
    [(26, "2"), (27, "2"), (28, "1"), (28, "2"), (30, "1"), (30, "2"),
     (31, "2"), (31, "3"), (51, "2"), (53, "1"), (53, "1"), (86, "1"), (86, "1")] := by
  rfl

end CnLaw.Semantics.YangtzeRiver.Controls
