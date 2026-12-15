import BitRace.Replay.Composite.SixPath
import BitRace.Replay.Composite.Bookend

/-! 间距族换成奇数基数，必须重新计算自动提取的二幂因子。 -/
namespace BitRace.Replay.Composite.Spaced

open ShortWord ShortWord.Bookend

variable {k j n p w a : ℕ}

theorem double (i : ℕ) : rep 6561 (2*i) = (6561^i+1)*rep 6561 i := by
  have h := geom (by decide : 1 < 6561) (2*i)
  rw [mul_comm 2 i,pow_mul,← geom (by decide : 1 < 6561) i] at h
  rw [mul_comm 2 i,← geom (by decide : 1 < 6561) i]
  norm_num at h ⊢
  nlinarith

theorem even_index (h : 2^k ∣ rep 6561 j) : 2^k ∣ j := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have he : rep 6561 j % 2 = j%2 := by
      clear h
      induction j with
      | zero => rfl
      | succ j hj => rw [rep]; omega
    rw [pow_succ'] at h
    obtain ⟨i,hi⟩ := (show 2 ∣ j by have := (dvd_mul_right 2 (2^k)).trans h; omega)
    rw [hi,double] at h
    have ht : 6561^i%4 = 1 := by
      have hmod := (show 6561 ≡ 1 [MOD 4] by decide).pow i
      simpa [Nat.ModEq] using hmod
    obtain ⟨t,ht',ht''⟩ : ∃ t, 6561^i+1 = 2*t ∧ t%2=1 :=
      ⟨(6561^i+1)/2,by omega,by omega⟩
    rw [ht',mul_assoc] at h
    have hc := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ht'')).pow_left k
    rw [hi,pow_succ']
    exact Nat.mul_dvd_mul_left _ (ih (hc.dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by decide) h)))

theorem auto_factor (hp : 1 ≤ p) (hd : 2^k ∣ rep 6561 p-1) : 2^k ∣ p-1 := by
  have he : rep 6561 p-1 = 6561*rep 6561 (p-1) := by
    conv => lhs; arg 1; arg 2; rw [← Nat.sub_add_cancel hp]
    rw [rep,Nat.add_sub_cancel]
  rw [he] at hd
  exact even_index (((by decide : Nat.Coprime 2 6561).pow_left k).dvd_of_dvd_mul_left hd)

theorem odd_select (m b : ℕ) [NeZero m] :
    ∃ p, p.Prime ∧ b < p ∧ 6561 < p ∧ 8 ∣ rep 6561 p-1 ∧ (rep 6561 p).Coprime m := by
  obtain ⟨e,l,hl,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne m) 3 (by decide)
  have h₃ := Nat.prime_three.coprime_iff_not_dvd.mpr hl
  have hc := Nat.coprime_mul_iff_right.mpr ⟨(by decide : Nat.Coprime 3 8),h₃⟩
  have ht : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at he; exact NeZero.ne m he)
  obtain ⟨p,hp,hb,hd⟩ := choose (by decide : 1 < 6561) (show 0 < 8*l by omega)
    (hc.pow_left 8) (b+6561)
  have hn : rep 6561 p = 6561*rep 6561 (p-1)+1 := by
    conv => lhs; arg 2; rw [← Nat.sub_add_cancel hp.one_lt.le]
    rw [rep]
  refine ⟨p,hp,by omega,by omega,(dvd_mul_right _ _).trans hd,?_⟩
  rw [he,Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ rep 6561 p)).symm.pow_right e,
    Nat.Coprime.of_dvd_right ((dvd_mul_left _ _).trans hd)
      ((Nat.coprime_self_sub_right (show 1 ≤ rep 6561 p by omega)).mpr (by simp))⟩

theorem odd_miss {m : ℕ} [NeZero m] (hp : 6561 < p)
    (hd : 8 ∣ rep 6561 p-1) (hc : (rep 6561 p).Coprime m) :
    let n := rep 6561 p
    p < n.size ∧ n%2 = 1 ∧ Dyadic.blocked (guard m) n = false ∧
      Dyadic.factor n ∣ p-1 ∧ Dyadic.hit n = false ∧ ∀ K, Dyadic.work K n = negative K n.size := by
  let n := rep 6561 p
  have hl : 2^(2*p) ≤ n := by
    have h : 2^(2*p) ≤ (2^8)^(p-1) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (h.trans (Nat.pow_le_pow_left (by decide : 2^8 ≤ 6561) _)).trans
      (bounds (by decide : 1 < 6561) (by omega : 1 ≤ p)).1
  have hi : 2*p < n.size := Nat.lt_size.mpr hl
  have hg : (2*p)^6 ≤ n := by
    rw [show 6=3*2 by decide,pow_mul]
    rw [mul_comm 2 p,pow_mul] at hl
    exact (Nat.pow_le_pow_left (Alternating.order_bound (by omega : 16 ≤ p)) 2).trans hl
  have hn : 1 < n := (one_lt_pow₀ (by decide : 1 < 2) (by omega : 2*p ≠ 0)).trans_le hl
  change 8 ∣ n-1 at hd
  have ho : n%2 = 1 := by omega
  obtain ⟨hf,_,_,r,t,he,hu⟩ := Dyadic.spec ho hn
  have hd' : Dyadic.factor n ∣ p-1 := by
    rw [he]
    apply auto_factor (by omega)
    rw [show rep 6561 p-1 = Dyadic.factor n*(2*t+1) by change n-1 = _; omega,he]
    exact dvd_mul_right _ _
  let f := Dyadic.factor n
  let u := 2*t+1
  have hk : 3 ≤ r+1 := by
    by_contra! h
    have : r ≤ 1 := by omega
    rw [he] at hu
    interval_cases r <;> norm_num at hu <;> omega
  have h₁ : f ≤ p-1 := Nat.le_of_dvd (by omega) hd'
  have h₂ : f^4 < n := by
    have h : f^4 < (2*p)^4 := Nat.pow_lt_pow_left (by omega) (by decide)
    exact h.trans_le ((Nat.pow_le_pow_right (by omega : 0 < 2*p) (by decide : 4 ≤ 6)).trans hg)
  have h₃ : f^3 ≤ u := by
    rw [pow_succ'] at h₂
    apply Nat.le_of_mul_le_mul_left _ (show 0 < f from hf)
    change n = f*u+1 at hu
    omega
  have h₄ : 1 < f := by unfold f; rw [he]; exact one_lt_pow₀ (by decide) (by omega)
  have h₅ : 1 < u := lt_of_lt_of_le (one_lt_pow₀ h₄ (by decide)) h₃
  have hr : 4*Radix.prodKey f u > Radix.sumKey f u ^ 2 := by
    have hs : Radix.sumKey f u ≤ f := Nat.mod_lt _ (by omega)
    have hp' : f^2-1 ≤ (u-1)/f := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < f)).mpr
      rw [Nat.sub_mul,one_mul,← pow_succ,show 2+1=3 by rfl]
      omega
    have := Nat.pow_le_pow_left hs 2
    have : 4 ≤ f^2 := Nat.pow_le_pow_left (by omega : 2 ≤ f) 2
    unfold Radix.prodKey
    omega
  change n = f*u+1 at hu
  obtain ⟨_,hw,_,hh,ht⟩ := negative_miss hk h₅ (by unfold u; omega) hc
    (by rw [← he]; exact hu) (by rw [← he]; exact hr)
  exact ⟨show p < n.size by omega,ho,hw,hd',hh,ht⟩

end BitRace.Replay.Composite.Spaced
