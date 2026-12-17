-- RuleGauge contributors · MIT · see data/government_procurement/LICENSE
import CnLaw.Semantics.Economic.GovernmentProcurement.Contest.Calendar

/-!
真实案例回放用的日历。每年一份，下标是当年的第几天（1 月 1 日为 0）。
放假与调休上班日逐条抄自国务院办公厅当年的节假日安排通知（出处见
`docs/topics/economic/government-procurement-cases.md`），不在通知里的周六、周日一律按休息日。
-/
namespace RuleGauge.Real

def leap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

def monthLength (y m : Nat) : Nat :=
  match m with
  | 2 => if leap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- 公历 y 年 m 月 d 日在当年的序号，1 月 1 日为 0。 -/
def ord (y m d : Nat) : Nat :=
  ((List.range (m - 1)).map (fun i => monthLength y (i + 1))).sum + d - 1

/-- 一年的工作日安排。`jan1` 是 1 月 1 日的星期（0 = 星期一）。 -/
structure Year where
  year : Nat
  jan1 : Nat
  off : List (Nat × Nat)
  on : List (Nat × Nat)

def Year.at (Y : Year) (md : Nat × Nat) : Nat := ord Y.year md.1 md.2

def Year.length (Y : Year) : Nat := if leap Y.year then 366 else 365

/-- 调休上班日优先；其余日子按周一至周五上班、法定放假日休息。 -/
def Year.workday (Y : Year) (n : Nat) : Bool :=
  if Y.on.any (fun md => Y.at md == n) then true
  else if Y.off.any (fun md => Y.at md == n) then false
  else (Y.jan1 + n) % 7 < 5

def Year.cal (Y : Year) : Contest.Calendar := (List.range Y.length).map Y.workday

/-- (a, b] 之间的工作日个数，用于以“工作日序号”表示的期限。 -/
def Year.between (Y : Year) (a b : Nat) : Nat :=
  ((List.range (b + 1)).filter (fun n => decide (a < n) && Y.workday n)).length

/-- start 之后（不含当日）的第 k 个工作日。 -/
def Year.after (Y : Year) (start k : Nat) : Option Nat :=
  (Contest.available Y.cal start [] false)[k - 1]?

/-- 区间 [a, b] 中的天。 -/
def span (a b : Nat) : List Nat := List.range' a (b + 1 - a)

def spanMD (m : Nat) (a b : Nat) : List (Nat × Nat) := (span a b).map (fun d => (m, d))

/-- 国办发明电〔2016〕17号。 -/
def y2017 : Year :=
  ⟨2017, 6,
    [(1,1),(1,2)] ++ spanMD 1 27 31 ++ spanMD 2 1 2 ++ spanMD 4 2 4 ++ [(5,1)] ++
      spanMD 5 28 30 ++ spanMD 10 1 8,
    [(1,22),(2,4),(4,1),(5,27),(9,30)]⟩

/-- 国办发明电〔2017〕12号；年末的元旦调休（12 月 29 日上班，30、31 日放假）
按国办发明电〔2018〕15号。 -/
def y2018 : Year :=
  ⟨2018, 0,
    [(1,1)] ++ spanMD 2 15 21 ++ spanMD 4 5 7 ++ [(4,29),(4,30),(5,1),(6,18),(9,24)] ++
      spanMD 10 1 7 ++ [(12,30),(12,31)],
    [(2,11),(2,24),(4,8),(4,28),(9,29),(9,30),(12,29)]⟩

/-- 国办发明电〔2018〕15号，劳动节按国办发明电〔2019〕3号调整。
2018 年 12 月 29 至 31 日的调休记在 `y2018`。 -/
def y2019 : Year :=
  ⟨2019, 1,
    [(1,1)] ++ spanMD 2 4 10 ++ [(4,5)] ++ spanMD 5 1 4 ++ [(6,7),(9,13)] ++
      spanMD 10 1 7,
    [(2,2),(2,3),(4,28),(5,5),(9,29),(10,12)]⟩

/-- 国办发明电〔2019〕16号；春节延长按国办发明电〔2020〕1号。 -/
def y2020 : Year :=
  ⟨2020, 2,
    [(1,1)] ++ spanMD 1 24 31 ++ spanMD 2 1 2 ++ spanMD 4 4 6 ++ spanMD 5 1 5 ++
      spanMD 6 25 27 ++ spanMD 10 1 8,
    [(1,19),(4,26),(5,9),(6,28),(9,27),(10,10)]⟩

/-- 国办发明电〔2021〕11号。 -/
def y2022 : Year :=
  ⟨2022, 5,
    spanMD 1 1 3 ++ spanMD 1 31 31 ++ spanMD 2 1 6 ++ spanMD 4 3 5 ++ [(4,30)] ++
      spanMD 5 1 4 ++ spanMD 6 3 5 ++ spanMD 9 10 12 ++ spanMD 10 1 7,
    [(1,29),(1,30),(4,2),(4,24),(5,7),(10,8),(10,9)]⟩

/-- 国办发明电〔2024〕12号。 -/
def y2025 : Year :=
  ⟨2025, 2,
    [(1,1)] ++ spanMD 1 28 31 ++ spanMD 2 1 4 ++ spanMD 4 4 6 ++ spanMD 5 1 5 ++
      [(5,31),(6,1),(6,2)] ++ spanMD 10 1 8,
    [(1,26),(2,8),(4,27),(9,28),(10,11)]⟩

/-- 跨年回放：2018 年接 2019 年，下标从 2018 年 1 月 1 日连续计。 -/
def cal2018to19 : Contest.Calendar := y2018.cal ++ y2019.cal

/-- 星期的抽查：几个已知日期落在正确的星期几。 -/
theorem weekday_spot :
    (y2018.jan1 + ord 2018 9 29) % 7 = 5 ∧ (y2019.jan1 + ord 2019 4 28) % 7 = 6 ∧
    (y2020.jan1 + ord 2020 10 10) % 7 = 5 ∧ (y2022.jan1 + ord 2022 8 26) % 7 = 4 ∧
    (y2025.jan1 + ord 2025 9 28) % 7 = 6 ∧ (y2017.jan1 + ord 2017 8 22) % 7 = 1 := by
  decide

end RuleGauge.Real
