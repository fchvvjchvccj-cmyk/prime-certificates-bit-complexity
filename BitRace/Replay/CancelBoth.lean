import BitRace.ProjectiveRace

/-! Compare x and y by cancelling low digits of their difference.
Reusing Mont.raw with a constant all-ones multiplier keeps the
intermediate values nonnegative. -/
namespace BitRace.PowerClass.Degree.Projective.Cancel
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont
variable {K N n x y t i : ℕ}

def value (K n y x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => raw K n (2^K-1) y (value K n y x j) / 2^K

theorem digit (K : ℕ) : (2^K-1)%2^K=2^K-1 :=
  Nat.mod_eq_of_lt (by have := pow_pos (by decide : 0<(2:ℕ)) K;omega)

theorem next (odd : Odd n) (K y t : ℕ) :
    ∃ a < 2^K, 2^K*(raw K n (2^K-1) y t / 2^K)+y = t+2^K*y+a*n := by
  let z := t+(2^K-1)*y
  refine ⟨(Mont.low K n z).val,(Mont.low K n z).isLt,?_⟩
  have d : raw K n (2^K-1) y t=z+(Mont.low K n z).val*n := by rw [raw,digit]
  rw [d,Nat.mul_div_cancel' (Mont.cancel odd K z)]
  have turn := congrArg (·*y) (Nat.sub_add_cancel (show 1 ≤ 2^K by
    exact Nat.succ_le_of_lt (by positivity)))
  dsimp only [z]
  linarith

theorem expansion (odd : Odd n) (K y x i : ℕ) :
    ∃ a < (2^K)^i, (2^K)^i*value K n y x i+y=x+(2^K)^i*y+a*n := by
  induction i with
  | zero => exact ⟨0,by simp,by simp [value]⟩
  | succ i ih =>
    obtain ⟨a,ha,rel⟩ := ih
    obtain ⟨d,hd,step⟩ := next odd K y (value K n y x i)
    refine ⟨a+(2^K)^i*d,?_,?_⟩
    · have top := Nat.mul_le_mul_left ((2^K)^i) hd
      rw [Nat.mul_succ] at top
      rw [pow_succ]
      omega
    rw [value,pow_succ]
    linarith only [rel,congrArg ((2^K)^i*·) step]

theorem fits (odd : Odd n) (xs : x < (2^K)^N) (space : y+n ≤ (2^K)^N) (i : ℕ) :
    value K n y x i < (2^K)^N := by
  induction i with
  | zero => exact xs
  | succ i ih =>
    let B := 2^K
    let D := B^N
    have pos : 0<B := by unfold B;positivity
    obtain ⟨d,le,r⟩ := next odd K y (value K n y x i)
    rw [value]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le B)
    have s : (B-1)*(y+n) ≤ (B-1)*D := Nat.mul_le_mul_left _ space
    have l := Nat.mul_le_mul_right n (show d ≤ B-1 by unfold B;omega)
    have ey : (B-1)*y+y=B*y := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ B from pos)]
    have ed : (B-1)*D+D=B*D := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1 ≤ B from pos)]
    unfold D B at *
    nlinarith only [r,ih,s,l,ey,ed]

end BitRace.PowerClass.Degree.Projective.Cancel


/-! With a two-sided bound on the difference, there are just
two possible terminal integers. No division by n is needed. -/
namespace BitRace.PowerClass.Degree.Projective.Cancel
variable {K R n x y a t : ℕ}

theorem two (l : y < t+n) (r : t < y+2*n) :
    t ≡ y [MOD n] ↔ t=y ∨ t=y+n := by
  constructor
  · intro h
    rcases le_or_gt y t with le|gt
    · obtain ⟨q,e⟩ := (Nat.modEq_iff_dvd' le).mp h.symm
      have small : q<2 := by
        apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
        nlinarith [Nat.sub_add_cancel le]
      interval_cases q <;> norm_num at e <;> omega
    · have div := (Nat.modEq_iff_dvd' gt.le).mp h
      have := Nat.le_of_dvd (by omega : 0 < y-t) div
      omega
  · rintro (rfl|rfl)
    · exact Nat.ModEq.refl _
    · simp [Nat.ModEq]

theorem criterion (odd : Odd n) (K i : ℕ)
    (xnear : x < y+(2^K)^i*n) (ynear : y < x+(2^K)^i*n) :
    x ≡ y [MOD n] ↔ value K n y x i=y ∨ value K n y x i=y+n := by
  obtain ⟨u,hu,eq⟩ := expansion odd K y x i
  let R := (2^K)^i
  let t := value K n y x i
  have pos : 0<R := by unfold R;positivity
  have left : y < t+n := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le R)
    change R*t+y=x+R*y+u*n at eq
    change y < x+R*n at ynear
    nlinarith
  have right : t < y+2*n := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le R)
    change R*t+y=x+R*y+u*n at eq
    change u < R at hu
    change x < y+R*n at xnear
    nlinarith
  rw [← two left right]
  have cp : n.Coprime R := ((Nat.coprime_two_right.mpr odd).pow_right K).pow_right i
  have pass : R*t+y ≡ x+R*y [MOD n] := by
    change R*t+y=x+R*y+u*n at eq
    rw [eq]
    simp [Nat.ModEq]
  constructor
  · intro h
    have q := pass.trans (h.add_right (R*y))
    rw [add_comm y] at q
    exact Nat.ModEq.cancel_left_of_coprime cp.gcd_eq_one (Nat.ModEq.add_right_cancel' _ q)
  · intro h
    have q := pass.symm.trans ((h.mul_left R).add_right y)
    rw [add_comm (R*y) y] at q
    exact Nat.ModEq.add_right_cancel' _ q

end BitRace.PowerClass.Degree.Projective.Cancel
