import BitRace.Replay.Barriers

/-! Lower bounds for a specific implementation choice. Separate addition
chains for projection and root verification cannot evade the sum of the two
chain lengths. Full-width writes must be justified by a trace before using
these results as a runtime obstruction. -/

namespace BitRace.OrderSample
open Replay

private theorem last_power {v : List ℕ} {x : ℕ} (hv : Chain v) (mem : x ∈ v) :
    x ≤ 2 ^ (v.length - 1) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have len := (List.getElem?_eq_some_iff.mp hi).choose
  exact (hv.exponent_le _ _ hi).trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Use two independent chains. Repeated squaring and addition-chain
sharing within either chain are allowed. -/
theorem two_powers {p F u : ℕ} {v w : List ℕ}
    (hp : p.Prime) (hb : 65 ≤ p.size) (rep : p = F*u + 1)
    (hv : Chain v) (hu : u ∈ v) (hw : Chain w) (hF : F ∈ w) :
    p.size - 1 ≤ (v.length - 1) + (w.length - 1) := by
  have lower : 2 ^ (p.size - 1) ≤ p := Nat.lt_size.mp (by omega)
  have odd := hp.eq_two_or_odd
  have neq : 2 ^ (p.size - 1) ≠ p := by
    rw [show p.size-1 = p.size-2+1 by omega, pow_succ]
    have := Nat.lt_two_pow_self (n := p.size - 2)
    omega
  have upper := Nat.mul_le_mul (last_power hv hu) (last_power hw hF)
  rw [mul_comm u F, ← pow_add] at upper
  by_contra! h
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  omega

/-- If F is only aiming for U+C, account for at least (b²−27b)/3−C
bits of saved writes compared with materializing each full-width result. -/
theorem write_saving {p F u steps saved C : ℕ} {v w : List ℕ}
    (hp : p.Prime) (hb : 65 ≤ p.size) (rep : p = F*u + 1)
    (hv : Chain v) (hu : u ∈ v) (hw : Chain w) (hF : F ∈ w)
    (trace : p.size * ((v.length-1) + (w.length-1)) ≤ steps + saved)
    (fast : steps ≤ CM.U p.size + C) :
    p.size^2 ≤ 27 * p.size + 3 * (saved + C) := by
  have low := Nat.mul_le_mul_left p.size (two_powers hp hb rep hv hu hw hF)
  rw [Nat.mul_sub, Nat.mul_one, ← sq] at low
  have := CM.U_upper p.size
  omega

/-- No strict F comparison is possible at this input if every successful
leaf pays for both full-width chains. The verifier may use a different method. -/
theorem no_materialized_pair {P : EF.Candidate} {p : ℕ} (hp : p.Prime) (hb : 65 ≤ p.size)
    (all : ∀ z ∈ P.M.ok p, ∃ (F u : ℕ) (v w : List ℕ),
      p = F*u+1 ∧ Chain v ∧ u ∈ v ∧ Chain w ∧ F ∈ w ∧
      p.size * ((v.length-1)+(w.length-1)) ≤ P.M.g p z) :
    ¬ EF.GenerateAt P.M p.size := by
  intro hf
  obtain ⟨z, hz, cheap⟩ := short_success (P := P) hf hp rfl
  obtain ⟨F,u,v,w,rep,hv,hu,hw,hF,paid⟩ := all z hz
  exact (cheap.trans (CM.U_lt_mul_pred hb)).not_ge
    ((Nat.mul_le_mul_left _ (two_powers hp hb rep hv hu hw hF)).trans paid)

end BitRace.OrderSample
