import tools.e3.FoldMix
namespace BitRace.Fold
variable {q j : ℕ}

theorem primeShort {p K : ℕ} (big : 1<p) (hp : 1<2^j)
    (pk : p=1+2^j*K) (lt : K<2^j*(2^j-1))
    (x : ZMod p) (ok : x^(2^j/2)= -1)
    (empty : ∀ a b : ℕ, 1≤a → 1≤b → K%2^j=a+b → K/2^j=a*b → False) : p.Prime := by
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : p≠1)
  have ev : Even (2^j : ℕ) := even_iff_two_dvd.mpr
    (dvd_pow_self _ (by intro h;rw [h,pow_zero] at hp;omega))
  have odd : Odd p := by rw [pk,add_comm];exact (ev.mul_right K).add_one
  have dir : 2^j ∣ q-1 := by
    let : Fact q.Prime := ⟨pr⟩
    have u : (ZMod.castHom dv (ZMod q) x)^(2^j/2)= -1 := by
      simpa only [map_pow,map_neg,map_one] using congrArg (ZMod.castHom dv (ZMod q)) ok
    have ne : (-1:ZMod q) ≠ 1 := by
      intro h
      have a : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by push_cast;linear_combination -h)
      have l := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp a
      subst q
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dv)
    have nz : ZMod.castHom dv (ZMod q) x ≠ 0 := by
      intro z
      rw [z,zero_pow (by omega : 2^j/2≠0)] at u
      exact neg_ne_zero.mpr one_ne_zero u.symm
    obtain ⟨_,f⟩ := Twin.full_two (by omega : 0<2^j) ev ne u
    have g := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2^j≠0)).mp (dvd_refl (2^j))
    rw [← f] at g
    exact ((pow_dvd_pow 2 g).trans (Nat.ordProj_dvd _ _)).trans (ZMod.orderOf_dvd_card_sub_one nz)
  by_contra bad
  obtain ⟨a,b,ap,ab,fac⟩ := product (P:=2^j) (e:=1) big pr dv bad
    (by simpa using dir) (by rw [mul_one];exact ⟨K,by omega⟩)
  have eq : K=2^j*(a*b)+a+b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<2^j by omega)
    nlinarith only [pk,fac]
  have h := short hp ap (by omega : 1≤b) eq lt
  exact empty a b ap (by omega) h.1 h.2
end BitRace.Fold
