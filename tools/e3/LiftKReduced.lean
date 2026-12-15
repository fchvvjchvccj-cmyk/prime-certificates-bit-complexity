import tools.e3.LiftKGate
namespace BitRace.LiftK
open BitRace.Fold

/-- 沿用上一轮同一素因子的证明，用对应分解排除替代大小门。 -/
theorem reduced {n p j d : ℕ} (pr : p.Prime) (po : Odd p) (hp : 1<2^j)
    (big : 1<n) (form : n=1+2^j*p*d) (clear : Clear n (2^j*p))
    (x : ZMod n) (neg : (x^(2^j/2))^p= -1) (non : x^(2^j/2)≠ -1) : n.Prime := by
  have ok : (x^p)^(2^j/2)= -1 := by rw [← pow_mul,mul_comm,pow_mul,neg]
  have ev : Even (2^j : ℕ) := even_iff_two_dvd.mpr
    (dvd_pow_self _ (by intro h;rw [h,pow_zero] at hp;omega))
  have odd : Odd n := by rw [form,add_comm];exact ((ev.mul_right p).mul_right d).add_one
  have co : p.Coprime n := by
    rw [form,mul_comm (2^j) p,mul_assoc]
    exact ((Nat.coprime_add_mul_left_left _ _ _).mpr (by simp)).symm
  have top : (x^(2^j))^p=1 := by
    have h := Nat.even_iff.mp ev
    rw [← pow_mul,mul_comm,pow_mul,show 2^j=2^j/2*2 by omega,pow_mul,ok];norm_num
  have diff : x^(2^j)≠1 := by
    intro wrong
    have h := Nat.even_iff.mp ev
    have square : (x^(2^j/2))^2=1 := by rw [← pow_mul,show 2^j/2*2=2^j by omega,wrong]
    obtain ⟨a,ha⟩ := po
    rw [ha,pow_succ,pow_mul,square,one_pow,one_mul] at neg
    contradiction
  obtain ⟨q,pq,dv,ne⟩ := visible big pr.pos co top diff
  have prq := pq
  have dir : 2^j ∣ q-1 := by
    let : Fact q.Prime := ⟨prq⟩
    have u : (ZMod.castHom dv (ZMod q) (x^p))^(2^j/2)= -1 := by
      simpa only [map_pow,map_neg,map_one] using congrArg (ZMod.castHom dv (ZMod q)) ok
    have ne : (-1:ZMod q) ≠ 1 := by
      intro h
      have a : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by push_cast;linear_combination -h)
      have l := (Nat.prime_dvd_prime_iff_eq prq Nat.prime_two).mp a
      subst q
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dv)
    have nz : ZMod.castHom dv (ZMod q) (x^p) ≠ 0 := by
      intro z
      rw [z,zero_pow (by omega : 2^j/2≠0)] at u
      exact neg_ne_zero.mpr one_ne_zero u.symm
    obtain ⟨_,f⟩ := Twin.full_two (by omega : 0<2^j) ev ne u
    have g := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2^j≠0)).mp (dvd_refl (2^j))
    rw [← f] at g
    exact ((pow_dvd_pow 2 g).trans (Nat.ordProj_dvd _ _)).trans (ZMod.orderOf_dvd_card_sub_one nz)

  let : Fact q.Prime := ⟨pq⟩
  let y := ZMod.castHom dv (ZMod q) (x^(2^j))
  have yt : y^p=1 := by unfold y;rw [← map_pow,top,map_one]
  have nz : y≠0 := by intro h;rw [h,zero_pow pr.ne_zero] at yt;exact zero_ne_one yt
  have op : orderOf y=p := by
    rcases pr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one yt) with h|h
    · have g := pow_orderOf_eq_one y
      rw [h,pow_one] at g
      exact (ne g).elim
    exact h
  have dq := ((Nat.coprime_two_left.mpr po).pow_left j).mul_dvd_of_dvd_of_dvd dir
    (show p ∣ q-1 by rw [← op];exact ZMod.orderOf_dvd_card_sub_one nz)
  by_contra bad
  obtain ⟨r,s,rp,rs,prod⟩ := product big pq dv bad dq (by rw [form];simp)
  exact clear r s rp (rp.trans rs) prod

theorem shortClear {n L K : ℕ} (big : 1<L) (nk : n=1+L*K)
    (lt : K<L*(L-1))
    (check : ∀ a b : ℕ, 1≤a → 1≤b → K%L=a+b → K/L=a*b → False) :
    Clear n L := by
  intro a b ap bp prod
  have eq : K=L*(a*b)+a+b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<L by omega)
    nlinarith only [nk,prod]
  have h := short big ap bp eq lt
  exact check a b ap bp h.1 h.2

theorem smallPrime {j p K : ℕ} (big : 1<p) (hp : 2<2^j)
    (pk : p=1+2^j*K) (small : p<(2^j)^2)
    (x : ZMod p) (ok : x^(2^j/2)= -1) : p.Prime := by
  have lt : K<2^j := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (2^j) h]
  apply primeShort big (by omega) pk (lt.trans_le (le_mul_of_one_le_right (Nat.zero_le _) (by omega))) x ok
  intro a b ap bp _ eq
  rw [Nat.div_eq_of_lt lt] at eq
  have : 0<a*b := by positivity
  omega
end BitRace.LiftK
