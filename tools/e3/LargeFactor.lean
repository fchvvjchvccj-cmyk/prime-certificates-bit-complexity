import tools.e3.SemiprimeRate

/-! 大素因子上的绝对例外数。只使用前端恢复的同一份标记字。 -/
namespace BitRace.Replay.Composite.Semiprime

open LiveReuse BitRace.Marked.MontGuard BitRace.EF.Criterion Finset Polynomial
open Classical
noncomputable section

variable {m n p d q a j : ℕ} {z : Bits}

structure Side (m n p d : ℕ) : Prop where
  start : 131072 ≤ m
  big : m ≤ n.size
  odd : Odd n
  eq : n = p*d
  prime : p.Prime
  other : 1 < d
  sep : d ≤ p

theorem Pair.side (h : Pair m n p q) : Side m n p q :=
  ⟨h.start,h.big,h.odd,h.eq,h.large,h.small.one_lt,h.sep.le⟩

/-- 任一素因子上的强制阶约束。另一因子无需是素数。 -/
theorem force (hp : p.Prime) (hd : 1 < d) (he : n = p*d)
    (ha : a^(n-1) ≡ 1 [MOD n]) :
    a^(Nat.gcd (p-1) (d-1)) ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hv := ha.of_dvd (show p ∣ n by rw [he]; exact dvd_mul_right _ _)
  have ht := power_one_iff.mpr hv
  have hn : 1 < n := by rw [he]; exact hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hx : (a : ZMod p) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega : n-1 ≠ 0)] at ht
    exact zero_ne_one ht
  have hb := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx)
  have hw := Nat.dvd_sub (orderOf_dvd_of_pow_eq_one ht) (hb.trans (dvd_mul_right _ d))
  have h₁ : n-1-(p-1)*d = d-1 := by
    rw [Nat.sub_mul,one_mul,← he]
    have := Nat.le_mul_of_pos_left d hp.pos
    omega
  rw [h₁] at hw
  exact power_one_iff.mp (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd hb hw))

theorem Side.rep (h : Side m n p d) (z : Bits) :
    Marked.base z ≡ value n z * radix n [MOD p] := by
  have hr : (radix n).Coprime n := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr h.odd
  exact (represented h.odd.pos hr).of_dvd (by rw [h.eq]; exact dvd_mul_right _ _)

theorem Side.raw_lt (h : Side m n p d) (hz : z ∈ words n) : Marked.base z < p := by
  have hm := h.start
  have hb := h.big
  have hf := Marked.square_fits (by omega : 2048 ≤ n.size)
  have hx := (Marked.interval z).2
  rw [mem_words.mp hz] at hx
  by_contra! le
  have ht := Nat.pow_lt_pow_left (le.trans_lt hx) (by decide : (2:ℕ) ≠ 0)
  have hh := Nat.mul_le_mul_left p h.sep
  rw [sq p] at ht
  have := h.eq
  omega

theorem Side.stop_implies (h : Side m n p d) (hz : z ∈ words n)
    (hs : ¬ Dispatch.reached 16384 m n z) : value n z ^ 12 ≡ 1 [MOD p] := by
  have h₁ : Frame.reject 16384 n (Marked.base z) = true := by
    by_contra! he
    exact hs ⟨h.big,h.odd,mem_words.mp hz,Bool.eq_false_of_not_eq_true he⟩
  have hh : (value n z)^12*Marked.base z ≡ Marked.base z [MOD n] := of_decide_eq_true h₁
  have hr := hh.of_dvd (show p ∣ n by rw [h.eq]; exact dvd_mul_right _ _)
  have ht := Frame.raw_base (by have := h.start; have := h.big; omega : 2048 ≤ n.size)
    (mem_words.mp hz)
  have hc := h.prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt ht.1 (h.raw_lt hz))
  apply Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one
  rwa [one_mul]

theorem Side.bound (h : Side m n p d) {D : Finset Bits} (hj : 0 < j)
    (sub : D ⊆ words n) (roots : ∀ z ∈ D, value n z ^ j ≡ 1 [MOD p]) : D.card ≤ j := by
  have : Fact p.Prime := ⟨h.prime⟩
  let f : (ZMod p)[X] := X^j-C 1
  have deg : f.natDegree = j := natDegree_X_pow_sub_C _
  have ne : f ≠ 0 := fun he => by rw [he,natDegree_zero] at deg; omega
  have size : f.roots.toFinset.card ≤ j :=
    f.roots.toFinset_card_le.trans ((card_roots' f).trans deg.le)
  apply le_trans _ size
  apply card_le_card_of_injOn (fun z => (value n z : ZMod p))
  · intro z hz
    rw [SetLike.mem_coe,Multiset.mem_toFinset,mem_roots ne,IsRoot.def]
    simp [f,power_one_iff.mpr (roots z hz)]
  · intro x hx y hy eq
    have ha := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
    have ht := (h.rep x).trans ((ha.mul_right (radix n)).trans (h.rep y).symm)
    exact Marked.injective (ht.eq_of_lt_of_lt (h.raw_lt (sub hx)) (h.raw_lt (sub hy)))

def stopped (m n : ℕ) := (words n).filter (fun z => ¬ Dispatch.reached 16384 m n z)
def escaped (m n : ℕ) := (words n).filter (fun z => ¬ Bad m n z)

theorem Side.twelve (h : Side m n p d) : (stopped m n).card ≤ 12 :=
  h.bound (by decide) (filter_subset _ _) fun _ hz =>
    h.stop_implies (mem_filter.mp hz).1 (mem_filter.mp hz).2

theorem Side.main (h : Side m n p d) (live : Dispatch.reached 16384 m n z)
    (no : ¬ Bad m n z) : value n z ^ (Nat.gcd (p-1) (d-1)) ≡ 1 [MOD p] := by
  have he : value n z ^ (n-1) % n = 1 := by
    by_contra hl
    have hn : 1 < n := Nat.lt_size.mp
      (show 1 < n.size by have := h.start; have := h.big; omega)
    exact no (by_factor h.start live (dvd_refl n) hn hl)
  apply force h.prime h.other h.eq
  have hn : 1 < n := Nat.lt_size.mp
    (show 1 < n.size by have := h.start; have := h.big; omega)
  rwa [Nat.ModEq,Nat.mod_eq_of_lt hn]

theorem Side.absolute (h : Side m n p d) :
    (escaped m n).card ≤ 12 + Nat.gcd (p-1) (d-1) := by
  have ht := card_filter_add_card_filter_not
    (s := escaped m n) (Dispatch.reached 16384 m n)
  have hg : 0 < Nat.gcd (p-1) (d-1) :=
    Nat.gcd_pos_of_pos_left _ (by have := h.prime.one_lt; omega)
  have hc : ((escaped m n).filter (Dispatch.reached 16384 m n)).card ≤
      Nat.gcd (p-1) (d-1) := by
    apply h.bound hg ((filter_subset _ _).trans (filter_subset _ _))
    intro z hz
    obtain ⟨hw,live⟩ := mem_filter.mp hz
    exact h.main live (mem_filter.mp hw).2
  have hs : ((escaped m n).filter (fun z => ¬ Dispatch.reached 16384 m n z)).card ≤ 12 := by
    apply le_trans _ h.twelve
    apply card_le_card
    intro z hz
    obtain ⟨hw,hn⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp hw).1,hn⟩
  omega

theorem Pair.period (h : Pair m n p q) : Nat.gcd (p-1) (q-1) ∣ 12 := by
  have hq := h.lo
  have hp := h.sep
  have he : p ≡ 13 [MOD q-1] := by
    have h₁ : q ≡ 1 [MOD q-1] :=
      ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr (dvd_refl _)).symm
    have ha := h.exponent
    rw [h.eq] at ha
    exact (by simpa using h₁.mul_left p : p*q ≡ p [MOD q-1]).symm.trans ha
  have hd := (Nat.modEq_iff_dvd' (by omega : 13 ≤ p)).mp he.symm
  have ht := Nat.dvd_sub (Nat.gcd_dvd_left (p-1) (q-1)) ((Nat.gcd_dvd_right _ _).trans hd)
  rwa [show p-1-(p-13) = 12 by omega] at ht

theorem Pair.all_live (h : Pair m n p q) (live : Dispatch.reached 16384 m n z) : Bad m n z := by
  by_contra no
  have hn : 1 < n := by have := h.residue; omega
  have hu : value n z ^ (n-1) ≡ 1 [MOD n] := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt hn]
    by_contra! he
    exact no (by_factor h.start live (dvd_refl n) hn he)
  have pow (t : ℕ) (ht : value n z ^ (Nat.gcd (p-1) (q-1)) ≡ 1 [MOD t]) :
      value n z ^ 12 ≡ 1 [MOD t] := by
    obtain ⟨k,hk⟩ := h.period
    rw [hk,pow_mul]
    simpa using ht.pow k
  have hp := pow p (force h.large h.small.one_lt h.eq hu)
  have hq := force h.small h.large.one_lt (h.eq.trans (mul_comm p q)) hu
  rw [Nat.gcd_comm] at hq
  have hc := (Nat.coprime_primes h.large h.small).mpr h.sep.ne'
  have hall : value n z ^ 12 ≡ 1 [MOD n] := by
    have ha := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hp,pow q hq⟩
    rwa [← h.eq] at ha
  have hit : Frame.reject 16384 n (Marked.base z) = true := by
    apply decide_eq_true
    change value n z ^ 12 * Marked.base z ≡ Marked.base z [MOD n]
    simpa only [one_mul] using hall.mul_right (Marked.base z)
  exact Bool.false_ne_true (live.2.2.2.symm.trans hit)

theorem Pair.exact (h : Pair m n p q) :
    escaped m n = stopped m n ∧ (escaped m n).card ≤ 12 := by
  have he : escaped m n = stopped m n := by
    ext z
    simp only [escaped,stopped,mem_filter]
    exact and_congr_right fun _ => not_congr ⟨Bad.live,h.all_live⟩
  exact ⟨he,he ▸ h.side.twelve⟩

end
end BitRace.Replay.Composite.Semiprime
