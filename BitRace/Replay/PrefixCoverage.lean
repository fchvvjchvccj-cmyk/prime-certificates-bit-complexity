import BitRace.Replay.PrefixScan

/-! Coverage under exactly the same high-order hypothesis as partial
projection. The controller does not have to form the projection. -/
namespace BitRace.ShortOrder.Prefix
open EF.Criterion EF.Criterion.LargeOrder

variable {p a u j e f c : ℕ} {seen : Bool} {l : List ℕ} {auth : ℕ → Bool}

theorem large_of_order (hu : u ≤ 2^j)
    (pos : 0 < f*u) (unit : a^(f*u) ≡ 1 [MOD p])
    (strong : 2^((p.size+1)/2+j) < orderOf (a : ZMod p)) : Long p f := by
  have d : orderOf (a : ZMod p) ∣ f*u := orderOf_dvd_of_pow_eq_one (power_one_iff.mpr unit)
  have le := Nat.le_of_dvd pos d
  apply Nat.lt_size.mpr
  by_contra! small
  rw [pow_add] at strong
  exact strong.not_ge (le.trans (Nat.mul_le_mul small.le hu))

theorem scan_complete (hp : p.Prime) (ha : 0 < a) (hu : u ≤ 2^j)
    (strong : 2^((p.size+1)/2+j) < orderOf (a : ZMod p))
    (paid : ∀ q ∈ l, Nat.Prime q ∧ auth q = true)
    (he : e = f * l.prod * u) (pos : 0 < e) (t : Tracks p a e f c) :
    (scan auth p a l e f c seen).yes = true := by
  induction l generalizing e f c seen with
  | nil =>
    simp only [List.prod_nil, mul_one] at he
    subst e
    rw [scan, ite_eq_left (large_of_order hu pos t.unit strong)]
    exact (finish_iff hp.one_lt).mpr ⟨.inr t.unit,t.paid hp⟩
  | cons q l ih =>
    have pri := (paid q List.mem_cons_self).1
    have aut := (paid q List.mem_cons_self).2
    have rest : ∀ r ∈ l, Nat.Prime r ∧ auth r = true :=
      fun r hr => paid r (List.mem_cons_of_mem _ hr)
    have rep : e = f * l.prod * u * q := by rw [he,List.prod_cons]; ring
    have div : q ∣ e := rep.symm ▸ dvd_mul_left _ _
    have eq : e / q = f*l.prod*u := by rw [rep, Nat.mul_div_cancel _ pri.pos]
    have ze : e/q*q = e := Nat.div_mul_cancel div
    have fd : f ∣ e/q := by rw [eq, mul_assoc]; exact dvd_mul_right _ _
    have allow := (show 2 ≤ q ∧ q ∣ e ∧ f ∣ e/q from ⟨pri.two_le,div,fd⟩)
    have lg : Long p e := by
      have d := orderOf_dvd_of_pow_eq_one (power_one_iff.mpr t.unit)
      apply Nat.lt_size.mpr
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)).trans
        (strong.le.trans (Nat.le_of_dvd pos d))
    have prev : Tracks p a (e/q*q) f c := by rwa [ze]
    rw [scan]
    split
    · exact (finish_iff hp.one_lt).mpr ⟨.inr t.unit,t.paid hp⟩
    simp only [Binary.value, withPower, withCheck]
    split
    next yes =>
      have hit : a^(e/q) ≡ 1 [MOD p] := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt]
      have lt : 0 < e/q := Nat.div_pos (Nat.le_of_dvd pos div) pri.pos
      exact ih rest eq lt (LargeOrder.drop prev fd hit)
    next no =>
      have miss : ¬ a^(e/q) ≡ 1 [MOD p] := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt]
      have keep := LargeOrder.keep hp.one_lt ha pri prev miss
      rw [ze] at keep
      exact ih rest (by rw [rep]; ring) pos keep

theorem complete (hp : p.Prime) (sp : Split p u l)
    (pr : ∀ q ∈ l, auth q = true)
    (hu : u ≤ 2^j) (ha : 0 < a) (lt : a < p)
    (strong : 2^((p.size+1)/2+j) < orderOf (a : ZMod p)) :
    (test auth p a l).yes = true := by
  have h := Nat.ModEq.pow_totient
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha lt)).symm
  rw [Nat.totient_prime hp] at h
  rw [test, ite_eq_left (show 0 < a ∧ a < p from ⟨ha,lt⟩)]
  apply scan_complete hp ha hu strong (fun q hq => ⟨sp.2 q hq,pr q hq⟩)
  · rw [one_mul,mul_comm]; have := sp.1; omega
  · have := hp.two_le; omega
  · exact (start _ _ _).track h

end BitRace.ShortOrder.Prefix
