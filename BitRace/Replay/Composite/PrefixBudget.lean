import BitRace.Replay.Composite.Monotone

/-! 对照执行保留被丢弃的 d+1 个前缀的任意后续。逐项计入实际成功和实际费用。 -/
namespace BitRace.Replay.Composite.ShortWord.Monotone

open Finset

def right (T : ℕ → Tree) (Y : Tree) : ℕ → Tree
  | 0 => Y
  | i+1 => .fork (T i) (right T Y i)

def full (T : ℕ → ℕ → Tree) (X : Tree) (Y : ℕ → Tree) : ℕ → Tree
  | 0 => X
  | j+1 => .fork (full T X Y j) (right (T j) (Y j) j)

variable (T : ℕ → ℕ → Tree) (X : Tree) (Y : ℕ → Tree) (d : ℕ) (R : ℚ)

theorem right_credit (U : ℕ → Tree) (Z : Tree) :
    ((right U Z d).credit R - (ones U d).credit R)*2^d = Z.credit R+1 := by
  induction d with
  | zero => simp [right,ones,Tree.credit]
  | succ d ih => rw [right,ones,Tree.credit,Tree.credit,pow_succ]; linarith

theorem exact_credit :
    ((full T X Y d).credit R - (tree T d).credit R)*2^d =
      X.credit R+1 + ∑ j ∈ range d, ((Y j).credit R+1) := by
  induction d with
  | zero => simp [full,tree,Prefix.tree,Tree.credit]
  | succ d ih =>
    rw [full,tree,Prefix.tree,Tree.credit,Tree.credit,pow_succ,sum_range_succ]
    unfold tree at ih
    linarith [right_credit d R (T d) (Y d)]

theorem exact_mass :
    ((full T X Y d).mass - (tree T d).mass)*2^d =
      X.mass + ∑ j ∈ range d, (Y j).mass := by
  have he := congrArg₂ (· - ·) (exact_credit T X Y d 1) (exact_credit T X Y d 0)
  rw [add_sub_add_comm,← sum_sub_distrib] at he
  have hh (t : Tree) : t.credit 1 + 1 - (t.credit 0 + 1) = t.mass := by
    rw [Tree.credit_exact,Tree.credit_exact]
    ring
  simp only [hh] at he
  simp only [Tree.credit_exact] at he
  linarith

theorem mass_bounds (t : Tree) : 0 ≤ t.mass ∧ t.mass ≤ 1 := by
  constructor
  · exact sum_nonneg fun _ _ => by unfold weight; positivity
  · have h : 0 ≤ t.bad.sum weight := sum_nonneg fun _ _ => by unfold weight; positivity
    rw [Tree.bad_mass] at h
    linarith

theorem loss :
    let δ := (full T X Y d).mass - (tree T d).mass
    0 ≤ δ ∧ δ ≤ (d+1:ℚ)/2^d := by
  dsimp only
  have hp : (0:ℚ) < 2^d := by positivity
  rw [← mul_nonneg_iff_of_pos_right hp,le_div_iff₀ hp,exact_mass]
  constructor
  · exact add_nonneg (mass_bounds X).1 (sum_nonneg fun j _ => (mass_bounds (Y j)).1)
  · have h := sum_le_sum (s := range d) (fun j _ => (mass_bounds (Y j)).2)
    simp at h
    linarith [(mass_bounds X).2]

theorem sharp :
    (full T (.halt true) (fun _ => .halt true) d).mass - (tree T d).mass =
      (d+1:ℚ)/2^d := by
  rw [eq_div_iff (by positivity : (2:ℚ)^d ≠ 0),exact_mass]
  have h : (Tree.halt true).mass = 1 := by
    have h₁ := Tree.credit_exact 1 (.halt true)
    have h₀ := Tree.credit_exact 0 (.halt true)
    simp only [Tree.credit,↓reduceIte] at h₁ h₀
    linarith
  simp [h,add_comm]

theorem credit_cap (t : Tree) : t.credit R+1 ≤ R*t.mass := by
  rw [Tree.credit_exact]
  have ht : ∀ z, 1 ≤ t.time z := by
    induction t with
    | halt ok => intro z; exact le_rfl
    | tick t ih => intro z; rw [Tree.time]; omega
    | fork l r ih il => rintro (_|⟨b,z⟩) <;> first | exact le_rfl | cases b <;> rw [Tree.time] <;> omega
  have hc : 1 ≤ t.leaves.sum (fun z => weight z * (t.cost z : ℚ)) := by
    rw [← t.mass_one]
    apply sum_le_sum
    intro z _
    apply le_mul_of_one_le_right (by unfold weight; positivity)
    exact_mod_cast (show 1 ≤ t.cost z by unfold Tree.cost; have := ht z; omega)
  linarith

theorem priced :
    (full T X Y d).credit R - (tree T d).credit R ≤
      R*((full T X Y d).mass - (tree T d).mass) := by
  rw [← mul_le_mul_iff_left₀ (show (0:ℚ) < 2^d by positivity),exact_credit,
    mul_assoc,exact_mass,mul_add,mul_sum]
  exact add_le_add (credit_cap R X) (sum_le_sum fun j _ => credit_cap R (Y j))

theorem transfer {ε A : ℚ} (hr : 0 ≤ R) (hm : 1-ε ≤ (full T X Y d).mass)
    (hs : A + R*((d+1:ℚ)/2^d) < (full T X Y d).credit R) :
    1-ε-(d+1:ℚ)/2^d ≤ (tree T d).mass ∧ A < (tree T d).credit R := by
  have h := (loss T X Y d).2
  exact ⟨by linarith,by linarith [priced T X Y d R,mul_le_mul_of_nonneg_left h hr]⟩

theorem pays {b : ℕ}
    (hs : (CM.U b:ℚ)*((d+1:ℚ)/2^d) < (full T X Y d).credit (CM.U b)) :
    (tree T d).Pays b := by
  rw [Tree.pays_iff_credit]
  exact (transfer T X Y d (CM.U b) (A := 0) (ε := 1) (by positivity)
    (by simpa using (mass_bounds (full T X Y d)).1) (by simpa using hs)).2

end BitRace.Replay.Composite.ShortWord.Monotone
