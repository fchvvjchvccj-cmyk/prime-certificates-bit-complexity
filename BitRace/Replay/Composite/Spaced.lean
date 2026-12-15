import BitRace.Replay.Composite.Repunit

/-! 位间距可以任意增大的广义重复数字。所有结论使用同一个输入和短字。 -/
namespace BitRace.Replay.Composite.Spaced

open BitRace.EF.Criterion ShortWord

def rep (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => x*rep x p+1

variable {x p k s n : ℕ}

theorem geom (hx : 1 < x) (p : ℕ) : (x-1)*rep x p+1 = x^p := by
  induction p with
  | zero => simp [rep]
  | succ p ih =>
    rw [rep,pow_succ,← ih]
    have := Nat.sub_add_cancel (show 1 ≤ x by omega)
    nlinarith

theorem bounds (hx : 1 < x) (hp : 1 ≤ p) :
    x^(p-1) ≤ rep x p ∧ rep x p < 2*x^(p-1) := by
  have h := geom hx p
  rw [show x^p = x*x^(p-1) by rw [← pow_succ',Nat.sub_add_cancel hp]] at h
  have h₀ : 0 < x^(p-1) := by positivity
  have hv := Nat.sub_add_cancel (show 1 ≤ x by omega)
  constructor
  · by_contra! hn
    nlinarith [Nat.mul_le_mul_left (x-1) hn.le]
  · by_contra! hn
    nlinarith [Nat.mul_le_mul_left (x-1) hn,Nat.mul_le_mul_right (x^(p-1)) hx]

theorem size_eq (hk : 1 ≤ k) (hp : 1 ≤ p) :
    (rep (2^k) p).size = k*(p-1)+1 := by
  obtain ⟨h,l⟩ := bounds (one_lt_pow₀ (by decide : 1 < 2) (by omega : k ≠ 0)) hp
  exact le_antisymm (Nat.size_le.mpr (by rw [pow_succ',pow_mul]; exact l))
    (Nat.lt_size.mpr (by rw [pow_mul]; exact h))

theorem composite_base {b : ℕ} (hb : 1 < b) (hk : 1 ≤ k) (hp : 3 ≤ p) : ¬ (rep (b^(2*k)) p).Prime := by
  let t := b^(k*p)
  let n := rep (b^(2*k)) p
  have hx : 1 < b^(2*k) := one_lt_pow₀ hb (by omega)
  have he : (b^(2*k)-1)*n+1 = t^2 := by
    unfold n t
    rw [geom hx,← pow_mul,← pow_mul]
    congr 1
    ring
  have hl : 1 < t := one_lt_pow₀ hb (by positivity)
  have ht : t+1 < n := by
    have hv : 2*t ≤ n := by
      unfold t n
      refine (Nat.mul_le_mul_right _ hb).trans ?_
      rw [← pow_succ']
      refine (Nat.pow_le_pow_right (by omega : 0 < b)
        (show k*p+1 ≤ 2*k*(p-1) by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)])).trans ?_
      rw [pow_mul]
      exact (bounds hx (by omega : 1 ≤ p)).1
    omega
  have hd : n ∣ (t+1)*(t-1) := by
    rw [Nat.mul_sub,mul_one,show (t+1)*t=t^2+t by ring,
      show t^2+t-(t+1) = (b^(2*k)-1)*n by omega]
    exact dvd_mul_left _ _
  intro h
  rcases h.dvd_mul.mp hd with h'|h' <;> have := Nat.le_of_dvd (by omega) h' <;> omega

theorem composite (hk : 1 ≤ k) (hp : 3 ≤ p) : ¬ (rep (2^(2*k)) p).Prime :=
  composite_base (by decide : 1 < 2) hk hp

theorem cancel (hx : 1 < x) (hp : 1 ≤ p)
    (hh : x^p ≡ x [MOD (x-1)*s]) : s ∣ rep x p-1 := by
  have h := (bounds hx hp).1
  have hl : 1 ≤ rep x p := (Nat.one_le_pow _ _ (by omega)).trans h
  have he : x^p = x+(x-1)*(rep x p-1) := by
    rw [← geom hx p,Nat.mul_sub,mul_one]
    have := Nat.mul_le_mul_left (x-1) hl
    omega
  have hd := (Nat.modEq_iff_dvd' (show x ≤ x^p by omega)).mp hh.symm
  rw [he,Nat.add_sub_cancel_left] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (by omega) hd

theorem choose (hx : 1 < x) (hs : 0 < s) (h : x.Coprime s) (b : ℕ) :
    ∃ p, p.Prime ∧ b < p ∧ s ∣ rep x p-1 := by
  have hc : x.Coprime ((x-1)*s) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_self_sub_right (by omega)).mpr (by simp),h⟩
  have ht : 0 < ((x-1)*s).totient := Nat.totient_pos.mpr (by
    exact Nat.mul_pos (by omega) (by omega))
  obtain ⟨p,hp,hb,hr⟩ := Nat.exists_prime_gt_modEq_one b ht.ne'
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hr.symm
  refine ⟨p,hp,hb,cancel hx hp.one_lt.le ?_⟩
  rw [show p = ((x-1)*s).totient*d+1 by have := hp.one_lt; omega,pow_succ,pow_mul]
  simpa using ((Nat.ModEq.pow_totient hc).pow d).mul_right x

theorem prime_dvd (hx : 1 < x) (hp : p.Prime) (hl : x < p) : p ∣ rep x p-1 := by
  have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hl)).symm
  have ht := (Nat.ModEq.pow_card_sub_one_eq_one hp hc).mul_right x
  rw [← pow_succ,Nat.sub_add_cancel hp.one_lt.le,one_mul,← geom hx p] at ht
  have hn : 1 ≤ rep x p := (Nat.one_le_pow _ _ (by omega)).trans (bounds hx hp.one_lt.le).1
  have he : (x-1)*rep x p+1 = x+(x-1)*(rep x p-1) := by
    rw [Nat.mul_sub,mul_one]
    have := Nat.mul_le_mul_left (x-1) hn
    omega
  rw [he] at ht
  have hd := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp ht.symm
  rw [Nat.add_sub_cancel_left] at hd
  exact (hp.dvd_mul.mp hd).resolve_left (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

theorem base_order {b : ℕ} (hb : 1 < b) (hk : 1 ≤ k) (hp : 3 ≤ p) :
    orderOf (b : ZMod (rep (b^k) p)) = k*p := by
  let n := rep (b^k) p
  have hx : 1 < b^k := one_lt_pow₀ hb (by omega)
  have hl : b^(k*(p-1)) ≤ n := by rw [pow_mul]; exact (bounds hx (by omega : 1 ≤ p)).1
  have hn : 1 < n := (one_lt_pow₀ hb (by
    exact (Nat.mul_pos hk (show 0 < p-1 by omega)).ne')).trans_le hl
  have h : b^(k*p) ≡ 1 [MOD n] := by
    rw [pow_mul,← geom hx]
    change (b^k-1)*n+1 ≡ 1 [MOD n]
    simp [Nat.ModEq]
  have hd : orderOf (b : ZMod n) ∣ k*p := by
    apply orderOf_dvd_of_pow_eq_one
    exact power_one_iff.mpr h
  have ho := Nat.pos_of_dvd_of_pos hd (by positivity)
  by_contra he
  have hs := Nat.le_of_dvd (by positivity) hd
  have ht := Nat.le_of_dvd (show 0 < k*p-orderOf (b : ZMod n) by
    change orderOf (b : ZMod n) ≠ k*p at he
    omega) (Nat.dvd_sub hd (dvd_refl _))
  have htw : 2*orderOf (b : ZMod n) ≤ k*p := by omega
  have hh : b^orderOf (b : ZMod n) < n :=
    (Nat.pow_lt_pow_right hb
      (show orderOf (b : ZMod n) < k*(p-1) by
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)])).trans_le hl
  have hv : b^orderOf (b : ZMod n) ≡ 1 [MOD n] :=
    power_one_iff.mp (pow_orderOf_eq_one _)
  rw [Nat.ModEq,Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt hn] at hv
  exact (one_lt_pow₀ hb ho.ne').ne' hv

theorem exact_order (hk : 1 ≤ k) (hp : 3 ≤ p) :
    orderOf (2 : ZMod (rep (2^k) p)) = k*p := by
  simpa using base_order (by decide : 1 < 2) hk hp

theorem width_residue (hs : 0 < s) (hp : 3 ≤ p) (hl : 8*s < p) :
    ¬ p ∣ width (rep (2^(8*s)) p).size := by
  rw [size_eq (by omega) (by omega)]
  have he : width (8*s*(p-1)+1)+(3*s-1) = p*(3*s) := by
    unfold width
    rw [show 8*s*(p-1) = 8*(s*p-s) by rw [← Nat.mul_sub_one]; ring]
    have : s ≤ s*p := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_comm p (3*s),mul_assoc 3]
    omega
  intro h
  have hd := Nat.dvd_sub (dvd_mul_right p (3*s)) h
  rw [← he,Nat.add_sub_cancel_left] at hd
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd

theorem word (hs : 0 < s) (hp : p.Prime) (hl : 2^(8*s) < p)
    (hd : 8*s*p ∣ rep (2^(8*s)) p-1) :
    let n := rep (2^(8*s)) p
    let a := 2^width n.size
    a^(n-1)%n = 1 ∧ p ∣ orderOf (a : ZMod n) ∧ orderOf (a : ZMod n)^3 ≤ n := by
  let k := 8*s
  let n := rep (2^k) p
  let w := width n.size
  let a := 2^w
  have hk : 8 ≤ k := by unfold k; omega
  have hi : k < p := (Nat.lt_two_pow_self).trans hl
  have ht : 16 ≤ p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    change 2^k < p at hl
    omega
  have hv : 2^(2*p) ≤ n := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*p ≤ k*(p-1) by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)])).trans ?_
    rw [pow_mul]
    exact (bounds (one_lt_pow₀ (by decide : 1 < 2) (by omega : k ≠ 0)) (by omega : 1 ≤ p)).1
  have hn : 1 < n := (one_lt_pow₀ (by decide : 1 < 2) (by omega : 2*p ≠ 0)).trans_le hv
  have he : orderOf (2 : ZMod n) = k*p := exact_order (by omega) (by omega)
  have hc : (a : ZMod n) = (2 : ZMod n)^w := by unfold a; push_cast; rfl
  have hu : orderOf (a : ZMod n) ∣ k*p := by
    apply orderOf_dvd_of_pow_eq_one
    rw [hc,← pow_mul,mul_comm,pow_mul,← he,pow_orderOf_eq_one,one_pow]
  refine ⟨?_,?_,?_⟩
  · have hr := power_one_iff.mp (orderOf_dvd_iff_pow_eq_one.mp (hu.trans hd))
    rw [Nat.ModEq,Nat.mod_eq_of_lt hn] at hr
    exact hr
  · have hr := pow_orderOf_eq_one (a : ZMod n)
    rw [hc,← pow_mul] at hr
    have h := orderOf_dvd_of_pow_eq_one hr
    rw [he] at h
    change p ∣ orderOf (a : ZMod n)
    rw [hc]
    exact (hp.dvd_mul.mp ((dvd_mul_left p k).trans h)).resolve_left
      (width_residue hs (by omega) hi)
  · have h₁ : orderOf (a : ZMod n) ≤ (2*p)^2 :=
      (Nat.le_of_dvd (by positivity) hu).trans (by nlinarith)
    refine (Nat.pow_le_pow_left h₁ 3).trans (le_trans ?_ hv)
    rw [← pow_mul,mul_comm 2 3,pow_mul,mul_comm 2 p,pow_mul]
    rw [mul_comm p 2]
    exact Nat.pow_le_pow_left (Alternating.order_bound ht) _

end BitRace.Replay.Composite.Spaced
