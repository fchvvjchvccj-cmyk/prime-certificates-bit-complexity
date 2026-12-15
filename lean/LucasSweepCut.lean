import tools.e3.ClockRun

/-! E3 的整趟函数在列边界左侧完全由初态与左侧旧列决定。 -/
namespace LucasSweepCut
open BitRace.Replay BitRace.Replay.Composite BitRace.Replay.Composite.Columns
variable {w : ℕ} {Q : Type}

theorem prefixRows (f : Rule Q w) (q : Q) (x y : List (Row w)) :
    (walk f q (x ++ y)).2.take x.length = (walk f q x).2 := by
  induction x generalizing q with
  | nil => simp [walk]
  | cons r x ih => simp [walk,ih]

/-- 每个元素都记录一趟开始时的控制态。中途的控制选择完全任意。 -/
def trace (f : Rule Q w) : List Q → List (Row w) → List (List (Row w))
  | [], _ => []
  | q::qs, x => (walk f q x).2 :: trace f qs (walk f q x).2

theorem replay (f : Rule Q w) (qs : List Q) (k : ℕ) (rows : List (Row w)) :
    (trace f qs rows).map (List.take k) = trace f qs (rows.take k) := by
  induction qs generalizing rows with
  | nil => rfl
  | cons q qs ih =>
    have hh : (walk f q rows).2.take k = (walk f q (rows.take k)).2 := by
      by_cases h : k ≤ rows.length
      · have e := prefixRows f q (rows.take k) (rows.drop k)
        rw [List.take_append_drop,List.length_take,min_eq_left h] at e
        exact e
      · rw [List.take_of_length_le (by rw [length_walk]; omega),
          List.take_of_length_le (by omega)]
    simp only [trace,List.map_cons,ih,hh]

/-- 真实带标记指令入口，计数位和状态均不隐去。 -/
theorem measured (P : Clock.Core Q w) (g : Clock.Digit) (q : Q) (i : Clock.Digit)
    (x y : List (Row (w+1))) (t k : ℕ)
    (eq : i.val+(g.val+1)*Clock.marks (x++y) = k+1) (ht : k < t) :
    Runs (Clock.motor P g) (start false (Clock.before q g i)) [] (pack (x++y)) []
      (Clock.clip (Clock.sweepTime w (x++y).length)
        (Clock.observe P t q ((x++y).map Clock.raw)) (k+1)) ∧
    (walk (Clock.counted P.f) (Clock.before q g i) (x++y)).2.take x.length =
    (walk (Clock.counted P.f) (Clock.before q g i) x).2 :=
  ⟨Clock.execute P g q _ i t k eq ht, prefixRows _ _ _ _⟩

/-- 悬而未决路径付足全部观察费。 -/
theorem cheap {A T B X s u : ℝ} (cap : B ≤ T) (full : T*u ≤ X) (hu : 0 ≤ u)
    (low : A+X < B*(s+u)) : A < B*s := by
  nlinarith

/-- 最高档的实际随机位数连同选档字仍不足以遍历素域。 -/
theorem short (b : ℕ) (h : 2097152 ≤ b) :
    12 + 288*((b+16385)/16384) < b-1 := by omega

end LucasSweepCut
