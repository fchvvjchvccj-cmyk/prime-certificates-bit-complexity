import BitRace.Replay.ReuseScan

/-! The lazy authorization rule and the retained-factor shortcut do not
cost any exceptional words in the high-order coverage theorem. -/
namespace BitRace.ShortOrder.Prefix.Reuse
open EF.Criterion EF.Criterion.LargeOrder

variable {p a u j e f c : ℕ} {seen : Bool} {l : List ℕ} {auth : ℕ → Bool}

theorem paid_ne_zero (hp : p.Prime) (t : Tracks p a e f c) : c ≠ 0 := by
  rintro rfl
  exact hp.ne_one ((t.paid hp).eq_one_of_dvd (dvd_zero _))

theorem was_seen (hp : p.Prime) (big : Long p f) (first : seen = false → f = 1) :
    seen = true := by
  cases h : seen
  · have := long_enough big
    rw [first h,one_pow] at this
    exact (this.not_ge hp.pos).elim
  · rfl

theorem scan_complete (hp : p.Prime) (ha : 0 < a) (hu : u ≤ 2^j)
    (strong : 2^((p.size+1)/2+j) < orderOf (a : ZMod p))
    (paid : ∀ q ∈ l, Nat.Prime q ∧ (q=2 ∨ auth q = true))
    (he : e = f * l.prod * u) (pos : 0 < e) (first : seen = false → f = 1) (t : Tracks p a e f c) :
    (scan auth p a l e f c seen).yes = true := by
  induction l generalizing e f c seen with
  | nil =>
    simp only [List.prod_nil, mul_one] at he
    subst e
    have big := large_of_order hu pos t.unit strong
    rw [scan,ite_eq_right (paid_ne_zero hp t),ite_eq_left big]
    exact was_seen hp big first
  | cons q l ih =>
    have pri := (paid q List.mem_cons_self).1
    have aut := (paid q List.mem_cons_self).2
    have rest : ∀ r ∈ l, Nat.Prime r ∧ (r=2 ∨ auth r = true) :=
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
    rw [scan,ite_eq_right (paid_ne_zero hp t)]
    split
    next big => exact was_seen hp big first
    simp only [Binary.value, withPower]
    split
    next repeatQ =>
      have known : seen = true := by
        cases hs : seen
        · rw [first hs] at repeatQ
          exact (pri.ne_one (Nat.dvd_one.mp repeatQ)).elim
        · rfl
      exact ih rest (by rw [rep]; ring) pos (by simp [known]) (enlarge repeatQ t)
    split
    next yes =>
      have hit : a^(e/q) ≡ 1 [MOD p] := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt]
      have lt : 0 < e/q := Nat.div_pos (Nat.le_of_dvd pos div) pri.pos
      exact ih rest eq lt (by simp) (LargeOrder.drop prev fd hit)
    next no =>
      have miss : ¬ a^(e/q) ≡ 1 [MOD p] := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt]
      have keep := LargeOrder.keep hp.one_lt ha pri prev miss
      rw [ze] at keep
      apply (retain_iff _ _ _ _ _ _).mpr
      exact ⟨aut,.inr (confirmed hp prev.unit no),ih rest (by rw [rep];ring) pos (by simp) keep⟩

theorem complete (hp : p.Prime) (sp : Split p u l)
    (pr : ∀ q ∈ l, q=2 ∨ auth q = true)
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
  · exact fun _ => rfl
  · exact (start _ _ _).track h

end BitRace.ShortOrder.Prefix.Reuse
