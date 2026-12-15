import BitRace.Replay.Composite.GapPlan

/-! 由最高位与奇商恢复重复数字结构。用项数和间距比较排除合数。 -/
namespace BitRace.Replay.Composite.CountGap

open Spaced

variable {n u k j p : ℕ}
/-- 当项数大于间距时，交换两个幂指数便得到两个足够小的因子。 -/
theorem swapped (hk : 2 ≤ k) (hp : k < p) : ¬ (rep (2^k) p).Prime := by
  let n := rep (2^k) p
  let y := 2^p
  have hx : 1 < 2^k := one_lt_pow₀ (by decide) (by omega)
  have hy : 1 < y := one_lt_pow₀ (by decide) (by omega)
  have hn : 2^(k*(p-1)) ≤ n := by
    rw [pow_mul]
    exact (bounds hx (by omega : 1 ≤ p)).1
  have a : y-1 < n := by
    have hl : p ≤ k*(p-1) := by
      have := Nat.mul_le_mul_right (p-1) hk
      omega
    have : y ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans hn
    omega
  have b : rep y k < n := by
    refine (bounds hy (by omega : 1 ≤ k)).2.trans_le (le_trans ?_ hn)
    unfold y
    rw [← pow_mul,← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_comm p]
    have := Nat.le_mul_of_pos_right p (show 0 < k by omega)
    rw [mul_comm p] at this
    omega
  have hd : n ∣ (y-1)*rep y k := by
    have he : (y-1)*rep y k+1 = (2^k-1)*n+1 := by
      rw [geom hy,show n = rep (2^k) p by rfl,geom hx]
      unfold y
      rw [← pow_mul,← pow_mul,mul_comm]
    rw [Nat.add_right_cancel he]
    exact dvd_mul_left _ _
  intro h
  have hpos : 0 < rep y k := lt_of_lt_of_le (by positivity) (bounds hy (by omega : 1 ≤ k)).1
  rcases h.dvd_mul.mp hd with h'|h'
  · exact a.not_ge (Nat.le_of_dvd (by omega) h')
  · exact b.not_ge (Nat.le_of_dvd hpos h')

def ones (n : ℕ) := n.bits.count true

theorem double (n : ℕ) : ones (2*n) = ones n := by
  by_cases h : n = 0
  · simp [h]
  · simp [ones,Nat.bit0_bits n h]

theorem shift (j n : ℕ) : ones (2^j*n) = ones n := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',mul_assoc,double,ih]

theorem count (hk : 0 < k) (p : ℕ) : ones (rep (2^k) p) = p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [rep,show 2^k = 2*2^(k-1) by rw [← pow_succ',Nat.sub_add_cancel hk],mul_assoc]
    have h (a : ℕ) : ones (2*a+1) = ones a+1 := by simp [ones,Nat.bit1_bits]
    rw [h,shift]
    rw [show 2*2^(k-1) = 2^k by rw [← pow_succ',Nat.sub_add_cancel hk],ih]

theorem recover (hk : 0 < k) (he : n = 2^k*u+1) (hd : n = u+2^j) :
    n = rep (2^k) (ones n) := by
  have hx : 1 < 2^k := one_lt_pow₀ (by decide) hk.ne'
  have h : (2^k-1)*u+1 = 2^j := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left u (by omega : 0 < 2^k)
    omega
  have dv : k ∣ j := by
    apply (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < 2)).mp
    rw [← h,Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  obtain ⟨r,hr⟩ := dv
  rw [hr,pow_mul,← geom hx] at h
  have hu := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2^k-1) (Nat.add_right_cancel h)
  have hn : n = rep (2^k) (r+1) := by rw [he,hu,rep]
  rw [hn,count hk]

def top (n u : ℕ) := ∃ j : ℕ, u < 2^j ∧ n = u+2^j

def hit (n k u : ℕ) := top n u ∧ 2 ≤ k ∧ k < ones n

theorem sound (he : n = 2^k*u+1) (h : hit n k u) : ¬ n.Prime := by
  obtain ⟨⟨j,_,hd⟩,hk,hl⟩ := h
  exact (recover (by omega) he hd).symm ▸ swapped hk hl

theorem catches (hk : 2 ≤ k) (hp : k < p) (he : n = rep (2^k) p) :
    n%2 = 1 ∧ Dyadic.factor n = 2^k ∧ hit n k ((n-1)/2^k) := by
  let X := 2^k
  let u := rep X (p-1)
  have hx : 1 < X := one_lt_pow₀ (by decide) (by omega)
  have hn : n = X*u+1 := by
    rw [he]
    unfold u
    conv => lhs; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
    rw [rep]
  have hdu : u%2 = 1 := by
    have hu : u = X*rep X (p-2)+1 := by unfold u; rw [show p-1=p-2+1 by omega,rep]
    have : 2 ∣ X*rep X (p-2) := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : k ≠ 0)) _
    omega
  have ho : n%2 = 1 := by
    have : 2 ∣ X*u := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : k ≠ 0)) _
    omega
  have hn' : 1 < n := by have := Nat.le_mul_of_pos_right X (show 0 < u by omega); omega
  have hf : Dyadic.factor n = X := by
    have hh := Dyadic.unique (r := k-1) (u := u/2) ho hn' (by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k),show 2*(u/2)+1 = u by omega]; exact hn)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hh
  have hm : (X-1)*u+1 = X^(p-1) := geom hx _
  have hm' : u < X^(p-1) := by
    have := Nat.le_mul_of_pos_left u (show 0 < X-1 by omega)
    omega
  have h₁ : n = u+X^(p-1) := by
    rw [hn,← hm,Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left u (show 0 < X by omega)
    omega
  refine ⟨ho,hf,⟨k*(p-1),?_,?_⟩,hk,by rw [he,count (by omega)]; exact hp⟩
  all_goals rw [show (n-1)/2^k = u by rw [hn,Nat.add_sub_cancel]; exact Nat.mul_div_cancel_left _ (by omega : 0 < X),pow_mul]
  · exact hm'
  · exact h₁

end BitRace.Replay.Composite.CountGap
