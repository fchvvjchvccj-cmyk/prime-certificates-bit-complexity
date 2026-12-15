import BitRace.Replay.Composite.GapWord

/-! 以 6 为底的实际短字在所有已有筛选之后仍可通过主幂。 -/
namespace BitRace.Replay.Composite.Spaced

open ShortWord ShortWord.Monotone BitRace.EF.Criterion

variable {n p a j d : ℕ}

theorem six_eq (hp : 3 ≤ p) :
    six p = 1679616*(1679616*rep (6^8) (p-2)+1)+1 := by
  unfold six
  conv => lhs; arg 2; rw [show p = p-2+1+1 by omega]
  rw [rep,rep]
  rfl

theorem select (m b : ℕ) [NeZero m] :
    ∃ p, p.Prime ∧ b < p ∧ 6^8 < p ∧ (six p).Coprime m := by
  obtain ⟨t,l,hl,hm⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne m)
  have hl' := Nat.odd_iff.mp hl
  obtain ⟨e,s,hs,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show l ≠ 0 by omega) 3 (by decide)
  have h₂ := Nat.Coprime.of_dvd_right (show s ∣ l by rw [he]; exact dvd_mul_left _ _)
    (Nat.coprime_two_left.mpr hl)
  have h₃ := Nat.prime_three.coprime_iff_not_dvd.mpr hs
  have hc : Nat.Coprime 6 s := Nat.coprime_mul_iff_left.mpr ⟨h₂,h₃⟩
  obtain ⟨p,hp,hb,hd⟩ := choose (by decide : 1 < 6^8) (by have := Nat.odd_iff.mp (Nat.coprime_two_left.mp h₂); omega : 0 < s)
    (hc.pow_left 8) (b+6^8)
  have hn := six_eq (show 3 ≤ p by omega)
  refine ⟨p,hp,by omega,by omega,?_⟩
  rw [hm,he,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  exact ⟨(Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right t,
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ six p)).symm.pow_right e,
    Nat.Coprime.of_dvd_right hd ((Nat.coprime_self_sub_right
      (show 1 ≤ six p by omega)).mpr (by simp))⟩

theorem oct_power {b : ℕ} (hbase : 2 ≤ b) (h8 : 8 ∣ rep (b^8) p-1) (hp : p.Prime) (hl : b^8 < p) (hj : ¬ p ∣ j) :
    let n := rep (b^8) p
    let a := b^j
    a^(n-1)%n = 1 ∧ p ≤ orderOf (a : ZMod n) ∧ orderOf (a : ZMod n)^3 ≤ n := by
  let n := rep (b^8) p
  let a := b^j
  have ht : 256 ≤ b^8 := Nat.pow_le_pow_left hbase 8
  have hn : 1 < n := by
    refine lt_of_lt_of_le ?_ (bounds (by omega : 1 < b^8) hp.one_lt.le).1
    exact one_lt_pow₀ (by omega) (by omega)
  have hd : 8*p ∣ n-1 := by
    have h := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 8) (by omega))).symm
    exact h.mul_dvd_of_dvd_of_dvd h8 (prime_dvd (by omega) hp hl)
  have he : orderOf (b : ZMod n) = 8*p := by
    exact base_order hbase (by decide) (by omega)
  have hc : (a : ZMod n) = (b : ZMod n)^j := by unfold a; rw [Nat.cast_pow]
  have hu : orderOf (a : ZMod n) ∣ 8*p := by
    apply orderOf_dvd_of_pow_eq_one
    rw [hc,← pow_mul,mul_comm,pow_mul,← he,pow_orderOf_eq_one,one_pow]
  have hv : 2^(2*p) ≤ n := by
    have h₁ : 2^(2*p) ≤ (2^8)^(p-1) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (h₁.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left hbase 8) _)).trans
      (bounds (by omega : 1 < b^8) hp.one_lt.le).1
  refine ⟨?_,?_,?_⟩
  · have hr := power_one_iff.mp (orderOf_dvd_iff_pow_eq_one.mp (hu.trans hd))
    rw [Nat.ModEq,Nat.mod_eq_of_lt hn] at hr
    exact hr
  · apply Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hu (by omega))
    have hr := pow_orderOf_eq_one (a : ZMod n)
    rw [hc,← pow_mul] at hr
    have h := orderOf_dvd_of_pow_eq_one hr
    rw [he] at h
    rw [hc]
    exact (hp.dvd_mul.mp ((dvd_mul_left p 8).trans h)).resolve_left hj
  · have h₁ : orderOf (a : ZMod n) ≤ (2*p)^2 :=
      (Nat.le_of_dvd (by omega) hu).trans (by nlinarith)
    refine (Nat.pow_le_pow_left h₁ 3).trans (le_trans ?_ hv)
    rw [← pow_mul,mul_comm 2 3,pow_mul,mul_comm 2 p,pow_mul,mul_comm p 2]
    exact Nat.pow_le_pow_left (Alternating.order_bound (by omega : 16 ≤ p)) _

theorem six_power (hp : p.Prime) (hl : 6^8 < p) (hj : ¬ p ∣ j) :
    let n := six p
    let a := 6^j
    a^(n-1)%n = 1 ∧ p ≤ orderOf (a : ZMod n) ∧ orderOf (a : ZMod n)^3 ≤ n := by
  have := six_eq (show 3 ≤ p by omega)
  exact oct_power (by decide : 2 ≤ 6) (by change 8 ∣ six p-1; omega) hp hl hj

theorem through (m b : ℕ) [NeZero m] (hl : 7 ≤ d) :
    ∃ p n i : ℕ, b < p ∧ p < n.size ∧ n = six p ∧ n%2 = 1 ∧ ¬ n.Prime ∧
      Dyadic.blocked (guard m) n = false ∧ Dyadic.factor n = 256 ∧
      Dyadic.hit n = false ∧ (∀ K, Dyadic.work K n = negative K n.size) ∧
      d ≤ width n.size ∧ i < 2^width n.size ∧ ¬ banned (Prefix.high d (width n.size) i) ∧
      let a := 1+i
      1 < a ∧ a < n ∧ a^(n-1)%n = 1 ∧ p ≤ orderOf (a : ZMod n) ∧
      orderOf (a : ZMod n)^3 ≤ n := by
  obtain ⟨p,hp,hb,hx,hc⟩ := select m (b+8*d)
  let n := six p
  have ht := six_eq (show 3 ≤ p by omega)
  let y := rep (6^8) (p-2)
  have hy : 0 < y := lt_of_lt_of_le (by positivity)
    (bounds (by decide : 1 < 6^8) (by omega : 1 ≤ p-2)).1
  let u := 6561*(1679616*y+1)
  have he : six p = 2^8*u+1 := by
    rw [ht]
    change 1679616*(1679616*y+1)+1 = 2^8*(6561*(1679616*y+1))+1
    ring
  have hr : 4*Radix.prodKey (2^8) u > Radix.sumKey (2^8) u ^ 2 := by
    have h : Radix.sumKey (2^8) u ≤ 256 := by unfold Radix.sumKey; omega
    have := Nat.pow_le_pow_left h 2
    have : 65536 < 4*Radix.prodKey (2^8) u := by unfold Radix.prodKey u; omega
    omega
  obtain ⟨ho,hw,hf,hh,hk⟩ := negative_miss (by decide : 3 ≤ 8)
    (by unfold u; omega : 1 < u) (by unfold u; omega) hc he hr
  have hi : p < n.size := by
    apply Nat.lt_size.mpr
    have h : 2^p ≤ (2^8)^(p-1) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (h.trans (Nat.pow_le_pow_left (by decide : 2^8 ≤ 6^8) _)).trans
      (bounds (by decide : 1 < 6^8) hp.one_lt.le).1
  have hd : d ≤ width n.size := by unfold width; omega
  obtain ⟨j,hj,hv,ha,hm⟩ := pick (by omega : 5 ≤ p) hl hd
  change 6^j ≤ 2^width n.size at ha
  have h₁ : 1 < 6^j := one_lt_pow₀ (by decide) hj.ne'
  have h₂ : 2^width n.size < n :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show width n.size < n.size-1 by unfold width; omega)).trans_le
      (Nat.lt_size.mp (by omega))
  have hcp : ¬ n.Prime := composite_base (by decide : 1 < 6)
    (by decide : 1 ≤ 4) (by omega : 3 ≤ p)
  refine ⟨p,n,6^j-1,by omega,hi,rfl,ho,hcp,hw,hf,hh,hk,hd,by omega,hm,?_⟩
  dsimp only
  rw [show 1+(6^j-1) = 6^j by omega]
  exact ⟨h₁,ha.trans_lt h₂,six_power hp hx hv⟩

end BitRace.Replay.Composite.Spaced
