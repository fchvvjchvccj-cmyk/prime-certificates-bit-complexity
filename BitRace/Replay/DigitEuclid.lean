import BitRace.Replay.DigitShort

/-! A stopped Euclidean algorithm computes a checked multiplier.
The iteration count does not count bit operations. -/
namespace BitRace.DigitClass
variable {F D A x y u v fuel : ℕ} {z : ℤ}

def pair : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℕ × ℤ
  | 0, _, _, _, y, _, v, z => (v,z*y)
  | t+1, F, A, x, y, u, v, z =>
    if A*y < F then (v,z*y)
    else pair t F A y (x%y) v (u+x/y*v) (-z)

structure State (F D A x y u v : ℕ) (z : ℤ) : Prop where
  order : y < x
  pos : 0 < v
  limit : v ≤ A
  orient : z = 1 ∨ z = -1
  det : v*x+u*y = F
  prev : (F:ℤ) ∣ (u:ℤ)*D+z*x
  now : (F:ℤ) ∣ (v:ℤ)*D-z*y

theorem State.move (h : State F D A x y u v z) (more : F ≤ A*y) :
    State F D A y (x%y) v (u+x/y*v) (-z) := by
  obtain ⟨ord,pos,le,orient,det,prev,now⟩ := h
  have yp : 0 < y := by nlinarith
  have qp : 0 < x/y := Nat.div_pos ord.le yp
  have id' : (u+x/y*v)*y+v*(x%y)=F := by
    calc
      _ = v*(x%y+y*(x/y))+u*y := by ring
      _ = F := by rw [Nat.mod_add_div,det]
  refine ⟨Nat.mod_lt _ yp,by positivity,?_,?_,id',?_,?_⟩
  · apply le_of_mul_le_mul_right _ yp
    omega
  · rcases orient with a|a <;> simp [a]
  · simpa only [neg_mul,← sub_eq_add_neg] using now
  · have e : (↑(x%y):ℤ)+y*(↑(x/y):ℤ) = x := by exact_mod_cast Nat.mod_add_div x y
    have dv := dvd_add prev (dvd_mul_of_dvd_right now (↑(x/y):ℤ))
    rw [Nat.cast_add,Nat.cast_mul]
    convert dv using 1
    linear_combination z*e

theorem State.done (h : State F D A x y u v z) (stop : A*y < F) :
    Near F D A v (z*y) := by
  have lo : (A:ℤ)*y < F := by exact_mod_cast stop
  have pos : (0:ℤ) ≤ A*(y:ℤ) := by positivity
  refine ⟨h.pos,h.limit,?_,?_,h.now⟩ <;>
    rcases h.orient with e|e <;> rw [e] <;> nlinarith

theorem State.paid (h : State F D A x y u v z) (cap : A*y < F*2^fuel) :
    let ans := pair (2*fuel) F A x y u v z
    Near F D A ans.1 ans.2 := by
  induction fuel generalizing x y u v z with
  | zero =>
    rw [pow_zero,mul_one] at cap
    exact h.done cap
  | succ t ih =>
    rw [Nat.mul_succ,pair]
    split
    next stop => exact h.done stop
    next go =>
      have nxt := h.move (le_of_not_gt go)
      rw [pair]
      split
      next low => exact nxt.done low
      next low =>
        have second := nxt.move (le_of_not_gt low)
        have small : 2*(y%(x%y)) < y := by
          have e := Nat.mod_add_div y (x%y)
          have l := nxt.order
          have q := Nat.div_pos l.le (show 0 < x%y by
            by_contra! no
            rw [show x%y=0 by omega,mul_zero] at low
            have := h.det;have := h.pos;have := h.order
            nlinarith)
          have more := Nat.le_mul_of_pos_right (x%y) q
          have := second.order
          omega
        apply ih second
        have m := Nat.mul_le_mul_left A small.le
        rw [pow_succ] at cap
        nlinarith

def obtainPair (F D A : ℕ) := pair (2*A.size) F A F D 0 1 1

theorem computes (digit : D < F) (pos : 0 < A) :
    Near F D A (obtainPair F D A).1 (obtainPair F D A).2 := by
  have h : State F D A F D 0 1 1 := by
    exact ⟨digit,by decide,pos,Or.inl rfl,by simp,by simp,by simp⟩
  apply h.paid
  rw [mul_comm F]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right D (Nat.lt_size_self A).le)
    (Nat.mul_lt_mul_of_pos_left digit (by positivity))

end BitRace.DigitClass
