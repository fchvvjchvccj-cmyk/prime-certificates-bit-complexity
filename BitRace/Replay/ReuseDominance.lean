import BitRace.Replay.ReuseCoverage

/-! Reusing a factor can never discard an accepting word of the
uncompressed algorithm, even for an arbitrary partial or malformed list. -/
namespace BitRace.ShortOrder.Prefix.Reuse
open EF.Criterion EF.Criterion.LargeOrder

variable {p n a e f c b : ℕ} {seen old : Bool} {l : List ℕ} {auth : ℕ → Bool}

theorem simulate (hp : p.Prime) (ha : 0 < a)
    (safe : ∀ q, auth q = true → Nat.Prime q)
    (first : seen = false → f = 1) (t : Tracks p a e f c)
    (h : (Prefix.scan auth p a l e f b old).yes = true) :
    (scan auth p a l e f c seen).yes = true := by
  induction l generalizing e f c b seen old with
  | nil =>
    rw [Prefix.scan] at h
    rw [scan, ite_eq_right (paid_ne_zero hp t)]
    by_cases big : Long p f
    · rw [ite_eq_left big]
      exact was_seen hp big first
    · rw [ite_eq_right big] at h
      split at h <;> contradiction
  | cons q l ih =>
    rw [Prefix.scan] at h
    rw [scan,ite_eq_right (paid_ne_zero hp t)]
    by_cases big : Long p f
    · rw [ite_eq_left big]
      exact was_seen hp big first
    rw [ite_eq_right big] at h ⊢
    by_cases large : Long p e
    case neg => simp [large,reject] at h
    simp only [ite_eq_left large, Binary.value, withPower, withCheck] at h ⊢
    by_cases ok : 2 ≤ q ∧ q ∣ e ∧ f ∣ e/q
    case neg => simp [ok,reject] at h
    rw [ite_eq_left ok] at h ⊢
    have eq := Nat.div_mul_cancel ok.2.1
    have prev : Tracks p a (e/q*q) f c := by rwa [eq]
    by_cases yes : a^(e/q)%p = 1
    · have hit : a^(e/q) ≡ 1 [MOD p] := by rwa [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt]
      rw [ite_eq_left yes] at h
      by_cases oldq : q ∣ f
      · have df : ¬ a^(e/q) ≡ 1 [MOD p] := by
          obtain ⟨r,pr,dv⟩ := Nat.exists_prime_and_dvd (by have := ok.1;omega : q ≠ 1)
          have co := t.forces (t.paid hp) r pr (dv.trans oldq)
          have ord : e/q ∣ e/r := by
            obtain ⟨j,eqj⟩ := dv
            have rep : e = r*((e/q)*j) := by
              calc
                _ = e/q*q := eq.symm
                _ = e/q*(r*j) := by rw [← eqj]
                _ = _ := by ring
            have ex : e/r = e/q*j := by
              conv => lhs; rw [rep,Nat.mul_div_cancel_left _ pr.pos]
            rw [ex]
            exact dvd_mul_right _ _
          intro hn
          obtain ⟨j,hj⟩ := ord
          have unit : a^(e/r) ≡ 1 [MOD p] := by
            rw [hj,pow_mul]; simpa only [one_pow] using hn.pow j
          exact (hp.coprime_iff_not_dvd.mp co)
            ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).mp unit.symm)
        exact (df hit).elim
      rw [ite_eq_right oldq,ite_eq_left yes]
      exact ih (by simp) (LargeOrder.drop prev ok.2.2 hit) h
    rw [ite_eq_right yes] at h
    split at h
    case isFalse => contradiction
    next aut =>
      by_cases oldq : q ∣ f
      · have hs : seen = true := by
          cases hs : seen
          · rw [first hs] at oldq
            exact ((safe q aut).ne_one (Nat.dvd_one.mp oldq)).elim
          · rfl
        rw [ite_eq_left oldq]
        exact ih (by simp [hs]) (enlarge oldq t) h
      rw [ite_eq_right oldq,ite_eq_right yes]
      have no : ¬ a^(e/q) ≡ 1 [MOD p] := by rwa [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt]
      have kept := LargeOrder.keep hp.one_lt ha (safe q aut) prev no
      rw [eq] at kept
      exact (retain_iff _ _ _ _ _ _).mpr ⟨.inr aut,.inr (confirmed hp prev.unit yes),
        ih (by simp) kept h⟩

theorem dominates (safe : ∀ q, auth q = true → Nat.Prime q)
    (yes : (Prefix.test auth n a l).yes = true) : (test auth n a l).yes = true := by
  have hp := Prefix.sound safe yes
  rw [Prefix.test] at yes
  rw [test]
  split at yes
  next range =>
    rw [ite_eq_left range]
    have unit := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt range.1 range.2)).symm
    rw [Nat.totient_prime hp] at unit
    exact simulate hp range.1 safe (by simp) ((start _ _ _).track unit) yes
  next => contradiction

end BitRace.ShortOrder.Prefix.Reuse
