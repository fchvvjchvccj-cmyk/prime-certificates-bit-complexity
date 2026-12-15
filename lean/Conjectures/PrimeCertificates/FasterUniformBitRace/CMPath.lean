import Mathlib

namespace BitRace.CM

-- 与母题的三个局部定义逐项一致。列表只存起点之后的节点。
def edges := fun (b : ℕ) (xs : List ℕ) => (b::xs).zip xs

def path := fun (b : ℕ) (xs : List ℕ) =>
  ((b::xs).getLast?.getD b) ≤ 64 ∧
  ∀ e ∈ edges b xs, 64 < e.1 ∧ e.1 / 2 + 2 ≤ e.2 ∧ e.2 < e.1

def bill := fun (b : ℕ) (xs : List ℕ) (k : ℕ) =>
  ((edges b xs).map (fun e => e.1 * (e.2 - 1 + k))).sum

def q (b : ℕ) := b / 2 + 2

variable {a b j k : ℕ} {xs : List ℕ}

theorem q_lt (h : 64 < b) : q b < b := by unfold q; omega

theorem q_mono : Monotone q := by
  intro a b h
  unfold q
  omega

theorem path_nil : path b [] ↔ b ≤ 64 := by simp [path, edges]

theorem path_cons : path b (j :: xs) ↔
    64 < b ∧ q b ≤ j ∧ j < b ∧ path j xs := by
  unfold path edges q
  rw [List.getLast?_cons_cons, List.getLast?_cons, List.zip_cons_cons, List.forall_mem_cons]
  simp only [Option.getD_some]
  tauto

theorem bill_cons : bill b (j :: xs) k = b * (j - 1 + k) + bill j xs k := by
  simp [bill, edges]

/-- 每次取允许的最小后继，至多 64 位时停止。 -/
def canonicalPath (b : ℕ) : List ℕ :=
  if _h : 64 < b then q b :: canonicalPath (q b) else []
termination_by b
decreasing_by exact q_lt _h

theorem path_canonical (b : ℕ) : path b (canonicalPath b) := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rw [canonicalPath]
    split
    · next h => exact path_cons.mpr ⟨h, le_rfl, q_lt h, ih _ (q_lt h)⟩
    · next h => exact path_nil.mpr (le_of_not_gt h)

theorem exists_path (b : ℕ) : ∃ xs, path b xs := ⟨_, path_canonical b⟩

/-- 按冻结首费递推。最优性由 minCost_le_bill 另证。 -/
def minCost (k b : ℕ) : ℕ :=
  if _h : 64 < b then b * (q b - 1 + k) + minCost k (q b) else 0
termination_by b
decreasing_by exact q_lt _h

def U := minCost 1
def V := minCost 0

theorem minCost_small (k : ℕ) (h : b ≤ 64) : minCost k b = 0 := by
  rw [minCost, dite_eq_right (not_lt.mpr h)]

theorem minCost_step (k : ℕ) (h : 64 < b) :
    minCost k b = b * (q b - 1 + k) + minCost k (q b) := by
  rw [minCost, dite_eq_left h]

theorem U_small (h : b ≤ 64) : U b = 0 := minCost_small 1 h
theorem V_small (h : b ≤ 64) : V b = 0 := minCost_small 0 h

theorem U_step (h : 64 < b) : U b = b * q b + U (q b) := by
  have hp : 1 ≤ q b := by unfold q; omega
  unfold U
  rw [minCost_step 1 h, Nat.sub_add_cancel hp]

theorem V_step (h : 64 < b) : V b = b * (q b - 1) + V (q b) :=
  minCost_step 0 h

theorem bill_canonical (b k : ℕ) : bill b (canonicalPath b) k = minCost k b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rw [canonicalPath, minCost]
    split
    · next h => rw [bill_cons, ih _ (q_lt h)]
    · simp [bill, edges]

theorem bill_U (b : ℕ) : bill b (canonicalPath b) 1 = U b := bill_canonical b 1
theorem bill_V (b : ℕ) : bill b (canonicalPath b) 0 = V b := bill_canonical b 0

-- 对较大的起点作强归纳，允许较小的起点在归纳步骤中任意变化。
theorem minCost_mono (k : ℕ) : Monotone (minCost k) := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases ha : a ≤ 64
    · rw [minCost_small k ha]
      exact Nat.zero_le _
    have hb : 64 < b := by omega
    have hq := q_mono hab
    rw [minCost_step k (lt_of_not_ge ha), minCost_step k hb]
    exact Nat.add_le_add
      (Nat.mul_le_mul hab (Nat.add_le_add_right (Nat.sub_le_sub_right hq 1) k))
      (ih _ (q_lt hb) hq)

theorem U_mono : Monotone U := minCost_mono 1
theorem V_mono : Monotone V := minCost_mono 0

theorem minCost_le_bill (k : ℕ) (hp : path b xs) : minCost k b ≤ bill b xs k := by
  induction xs generalizing b with
  | nil =>
    rw [minCost_small k (path_nil.mp hp)]
    exact Nat.zero_le _
  | cons j xs ih =>
    obtain ⟨hb, hj, _, ht⟩ := path_cons.mp hp
    rw [minCost_step k hb, bill_cons]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left b (Nat.add_le_add_right (Nat.sub_le_sub_right hj 1) k))
      ((minCost_mono k hj).trans (ih ht))

theorem U_le_bill (hp : path b xs) : U b ≤ bill b xs 1 := minCost_le_bill 1 hp
theorem V_le_bill (hp : path b xs) : V b ≤ bill b xs 0 := minCost_le_bill 0 hp

/-- 把 2j ≥ b+3 分别乘以 3b 和平方，避免在自然数上展开截断减法。 -/
theorem edge_lower (hj : q b ≤ j) :
    4 * b^2 + 9 * (b+1) ≤ 6 * b * (j-1) + 4 * j^2 := by
  unfold q at hj
  have h₁ : b + 1 ≤ 2 * (j - 1) := by omega
  have h₂ : b + 3 ≤ 2 * j := by omega
  linarith only [Nat.mul_le_mul_left (3 * b) h₁, Nat.pow_le_pow_left h₂ 2]

-- 先给出后缀上不含线性余项的界，包括空路径。
theorem square_le_bill (hp : path b xs) :
    4 * b^2 ≤ 6 * bill b xs 0 + 16384 := by
  induction xs generalizing b with
  | nil =>
    have hb := path_nil.mp hp
    linarith only [Nat.pow_le_pow_left hb 2, Nat.zero_le (bill b [] 0)]
  | cons j xs ih =>
    obtain ⟨_, hj, _, ht⟩ := path_cons.mp hp
    rw [bill_cons, Nat.add_zero]
    linarith only [edge_lower hj, ih ht, Nat.zero_le b]

theorem bill_lower (hb : 65 ≤ b) (hp : path b xs) :
    4 * b^2 + 9 * (b+1) ≤ 6 * bill b xs 0 + 16384 := by
  cases xs with
  | nil => exact ((Nat.not_le_of_lt hb) (path_nil.mp hp)).elim
  | cons j xs =>
    obtain ⟨_, hj, _, ht⟩ := path_cons.mp hp
    rw [bill_cons, Nat.add_zero]
    linarith only [edge_lower hj, square_le_bill ht]

theorem V_lower (hb : 65 ≤ b) :
    4 * b^2 + 9 * (b+1) ≤ 6 * V b + 16384 := by
  rw [← bill_V]
  exact bill_lower hb (path_canonical b)

theorem U_upper (b : ℕ) : 3 * U b ≤ 2 * b^2 + 24 * b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : b ≤ 64
    · rw [U_small hb, Nat.mul_zero]
      exact Nat.zero_le _
    have h : 64 < b := by omega
    have hq : 2 * q b ≤ b + 4 := by unfold q; omega
    rw [U_step h]
    calc
      _ ≤ 3 * b * q b + 2 * (q b)^2 + 24 * q b := by
        linarith only [ih _ (q_lt h)]
      _ ≤ 2 * b^2 + 22 * b + 56 := by
        linarith only [hq, Nat.mul_le_mul_left b hq, Nat.pow_le_pow_left hq 2]
      _ ≤ _ := by omega

theorem V_le_U (b : ℕ) : V b ≤ U b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : b ≤ 64
    · rw [V_small hb]
      exact Nat.zero_le _
    have h : 64 < b := by omega
    rw [V_step h, U_step h]
    exact Nat.add_le_add (Nat.mul_le_mul_left b (Nat.sub_le _ _)) (ih _ (q_lt h))

theorem V_lt_U (hb : 65 ≤ b) : V b < U b := by
  rw [V_step hb, U_step hb]
  have hq : q b - 1 < q b := by unfold q; omega
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hq (by omega)) (V_le_U _)

theorem U_lt_mul_pred (hb : 65 ≤ b) : U b < b * (b - 1) := by
  have h : 27 * b < b * b := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hu := U_upper b
  rw [sq] at hu
  rw [Nat.mul_sub, Nat.mul_one]
  omega

theorem U_le_square (hb : 65 ≤ b) : U b ≤ b^2 := by
  rw [sq]
  exact (U_lt_mul_pred hb).le.trans (Nat.mul_le_mul_left b (Nat.sub_le _ _))

theorem two_sq_lt_three_V (hb : 2048 ≤ b) : 2 * b^2 < 3 * V b := by
  have := V_lower (b := b) (by omega)
  omega

theorem two_sq_lt_three_U (hb : 2048 ≤ b) : 2 * b^2 < 3 * U b :=
  (two_sq_lt_three_V hb).trans_le (Nat.mul_le_mul_left _ (V_le_U b))

open Filter Asymptotics

/-- 取实数值，从 2048 位起误差非负且至多为 8b。 -/
theorem cost_error_isBigO {f : ℕ → ℕ} (h₁ : ∀ b, V b ≤ f b) (h₂ : ∀ b, f b ≤ U b) :
    (fun b : ℕ => (f b : ℝ) - 2 / 3 * (b : ℝ)^2) =O[atTop] (fun b : ℕ => (b : ℝ)) := by
  apply IsBigO.of_bound 8
  filter_upwards [eventually_ge_atTop 2048] with b hb
  have hl := (two_sq_lt_three_V hb).trans_le (Nat.mul_le_mul_left 3 (h₁ b))
  have hu := (Nat.mul_le_mul_left 3 (h₂ b)).trans (U_upper b)
  have hl' : 2 * (b : ℝ)^2 < 3 * (f b : ℝ) := by exact_mod_cast hl
  have hu' : 3 * (f b : ℝ) ≤ 2 * (b : ℝ)^2 + 24 * b := by exact_mod_cast hu
  have hn : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, abs_le]
  constructor <;> linarith

theorem U_error_isBigO :
    (fun b : ℕ => (U b : ℝ) - 2 / 3 * (b : ℝ)^2) =O[atTop] (fun b : ℕ => (b : ℝ)) :=
  cost_error_isBigO V_le_U (fun _ => le_rfl)

theorem V_error_isBigO :
    (fun b : ℕ => (V b : ℝ) - 2 / 3 * (b : ℝ)^2) =O[atTop] (fun b : ℕ => (b : ℝ)) :=
  cost_error_isBigO (fun _ => le_rfl) V_le_U

theorem gen_iff (b : ℕ) (G : ℚ) :
    (∀ xs, path b xs → G < (bill b xs 1 : ℚ)) ↔ G < (U b : ℚ) := by
  constructor
  · intro h
    rw [← bill_U]
    exact h _ (path_canonical b)
  · intro h xs hp
    exact h.trans_le (Nat.cast_le.mpr (U_le_bill hp))

theorem ver_iff (b v : ℕ) :
    (∀ xs, path b xs → v < bill b xs 0) ↔ v < V b := by
  constructor
  · intro h
    rw [← bill_V]
    exact h _ (path_canonical b)
  · intro h xs hp
    exact h.trans_le (V_le_bill hp)

/-- 匹配母题每个位数的整个路径部分，保留所有素数及核验输入的量词。 -/
theorem cm_iff (b : ℕ) (G : ℕ → ℚ) (v : ℕ → List Bool → ℕ) (budget : ℕ → ℕ) :
    ((∃ xs, path b xs) ∧
      ∀ xs, path b xs →
        (∀ p : ℕ, p.Prime → p.size = b → G p < (bill b xs 1 : ℚ)) ∧
        (∀ (n : ℕ) (c : List Bool), n.size = b → c.length ≤ budget b → v n c < bill b xs 0)) ↔
    (∀ p : ℕ, p.Prime → p.size = b → G p < (U b : ℚ)) ∧
    (∀ (n : ℕ) (c : List Bool), n.size = b → c.length ≤ budget b → v n c < V b) := by
  constructor
  · rintro ⟨_, h⟩
    simpa only [bill_U, bill_V] using h _ (path_canonical b)
  · rintro ⟨hg, hv⟩
    refine ⟨exists_path b, fun xs hp => ⟨?_, ?_⟩⟩
    · exact fun p hpr hs => (gen_iff b _).mpr (hg p hpr hs) xs hp
    · exact fun n c hs hc => (ver_iff b _).mpr (hv n c hs hc) xs hp

end BitRace.CM
