import BitRace.Replay.LogPlan

/-! 给任意奇模数的低阶前筛建立唯一性，输入可以是零因子。 -/

namespace BitRace.Focus.Isolate
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Marked.MontGuard
variable {K n x y A B X R k w l b : ℕ} {z v : Bits}

abbrev Exposed (n R x : ℕ) := x^12*x ≡ R^12*x [MOD n]

theorem exposed (ho : Odd n) (fail : Frame.reject K n x = true) :
    Exposed n ((2^K)^limbs n.size K) x := by
  let R := (2^K)^limbs n.size K
  let a := decode n R x
  have start : x ≡ a*R [MOD n] :=
    represented ho.pos (((Nat.coprime_two_left.mpr ho).pow_left K).pow_left _)
  have eq : a^12*x ≡ x [MOD n] := of_decide_eq_true fail
  apply ((start.pow 12).mul_right x).trans
  rw [show (a*R)^12*x=R^12*(a^12*x) by ring]
  exact eq.mul_left _

theorem literal (small : 14*w<n.size) (a : A<2^w) (b : B<2^w)
    (p : 0<X) (c : X<2^(2*w)) (eq : A^12*X ≡ B^12*X [MOD n]) : A=B := by
  have lo (x : ℕ) (hx : x<2^w) : x^12*X<n := by
    have h := Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left hx (by decide : 12 ≠ 0))
      c.le (by positivity)
    rw [←pow_mul,←pow_add, show w*12+2*w=14*w by omega] at h
    exact h.trans_le (Nat.lt_size.mp small)
  exact Nat.pow_left_injective (by decide : 12≠0)
    (Nat.eq_of_mul_eq_mul_right p (eq.eq_of_lt_of_lt (lo _ a) (lo _ b)))

theorem lone (small : 14*w<n.size) (px : 0<x) (sx : x<2^w) (py : 0<y) (sy : y<2^w)
    (a : Exposed n R x) (b : Exposed n R y) : x=y := by
  have eq := (a.mul_right y).trans (show R^12*x*y ≡ y^12*(x*y) [MOD n] by
    simpa only [mul_assoc,mul_comm y x] using b.symm.mul_right x)
  apply literal small sx sy (Nat.mul_pos px py)
  · rw [two_mul,pow_add]
    exact (Nat.mul_lt_mul_of_pos_right sx py).trans
      (Nat.mul_lt_mul_of_pos_left sy (by positivity))
  · rwa [←mul_assoc (x^12)]

theorem room (hb : 131072 ≤ b) : 100*(Sample.width 3 b+4) < b := by
  obtain ⟨hs,g⟩ := Sample.logarithm hb
  unfold Sample.width Sample.amount
  have h := Nat.mul_le_mul_right b.size hs
  have i := Nat.mul_le_mul_right (b.size^2) hs
  nlinarith

theorem marked (hb : 131072 ≤ n.size) (ho : Odd n)
    (a : z.length=Sample.width 3 n.size) (b : v.length=Sample.width 3 n.size)
    (fz : Frame.reject K n (Marked.base z) = true)
    (fv : Frame.reject K n (Marked.base v) = true) : z=v := by
  obtain ⟨pz,sz⟩ := Marked.interval z
  obtain ⟨pv,sv⟩ := Marked.interval v
  rw [a] at sz
  rw [b] at sv
  exact Marked.injective (lone (by have := room hb;omega) (lt_of_lt_of_le (by positivity) pz) sz
    (lt_of_lt_of_le (by positivity) pv) sv (exposed ho fz) (exposed ho fv))

end BitRace.Focus.Isolate
