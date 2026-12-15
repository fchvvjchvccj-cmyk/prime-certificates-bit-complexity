import BitRace.Replay.FourthCore

/-! A polynomial range of seed primes gives a global order above
the square-root threshold. The rational products are only counted. -/
namespace BitRace.ShortSeeds.Fourth
open EF.Criterion EF.Criterion.Smooth Finset

variable {n H k : ℕ} {g : ZMod n}

def Generates (g : ZMod n) (H : ℕ) := ∀ q ∈ pool H, member g q

theorem product (h : Generates g H) {A : Finset ℕ} (sub : A ⊆ pool H) :
    member g (amount A) := by
  classical
  have get := fun (q : ℕ) (hq : q ∈ pool H) => h q hq
  unfold member at get
  choose! l hl using get
  refine ⟨∑ q ∈ A, l q,?_⟩
  rw [amount,Nat.cast_prod,← Finset.prod_pow_eq_pow_sum]
  exact prod_congr rfl fun _ hq => hl _ (sub hq)

theorem includes (h : Generates g H) {z : Ratio} (hz : z ∈ ratios H k) :
    member g (value n z) := by
  obtain ⟨a,b,_⟩ := mem_ratios hz
  obtain ⟨l,hl⟩ := product h a
  obtain ⟨m,hm⟩ := product h b
  exact ⟨l+m*(n-2),by rw [value,Nat.cast_mul,Nat.cast_pow,pow_add,pow_mul,hl,hm]⟩

theorem global_order (hn : 2 ≤ n) (eq : g^(n-1) = 1) (h : Generates g H)
    (fit : H^(k+k) < n) (cap : n < (ratios H k).card^2) :
    n < orderOf g ^ 2 := by
  classical
  have w : Witnesses n H :=
    fun p hp => power_one_iff.mp (power eq (h p hp))
  have pos : 0 < orderOf g := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one eq) (by omega)
  let S := ratios H k
  have get (z) (hz : z ∈ S) : ∃ a : ℕ, g^a = (value n z : ZMod n) := includes h hz
  choose! a ha using get
  let f (z : Ratio) := a z % orderOf g
  have le : S.card ≤ (range (orderOf g)).card := by
    apply card_le_card_of_injOn f
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ pos)
    · intro z hz y hy same
      apply value_inj hn w fit hz hy
      rw [← ZMod.natCast_eq_natCast_iff,← ha z hz,← ha y hy]
      exact pow_eq_pow_of_modEq (show a z ≡ a y [MOD orderOf g] from same) (pow_orderOf_eq_one g)
  rw [card_range] at le
  exact cap.trans_le (Nat.pow_le_pow_left le 2)

theorem high (hn : 2 ≤ n) (hb : 2^20 ≤ n.size) (eq : g^(n-1) = 1)
    (h : Generates g (EF.Criterion.Smooth.cutoff n.size)) : n < orderOf g ^ 2 := by
  obtain ⟨fit,size⟩ := capacity hn hb rfl rfl rfl
  rw [← card_ratios] at size
  exact global_order hn eq h fit size

end BitRace.ShortSeeds.Fourth
