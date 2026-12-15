import tools.e3.DuoXFrob
namespace BitRace.DualGate
open LatticeEnd

variable {E : Type} [Field E] {u v : E} {n f h p : ℕ}

/-- 只用两个半阶等式获取方向。两根允许恶意指定，只需检查乘积和幂。 -/
theorem direction (a : 1 ≤ n) (o : Odd n) (y : v≠0)
    (l : (u*v)^((n-1)/2) = -1) (r : (u/v)^((n+1)/2) = -1) :
    u^n=v := by
  rw [Nat.odd_iff] at o
  have e := congrArg₂ (· * ·) l r
  rw [mul_pow,div_pow,neg_mul_neg,one_mul,show (n+1)/2=(n-1)/2+1 by omega,
    pow_succ,pow_succ] at e
  field_simp at e
  rw [show n=(n-1)/2+(n-1)/2+1 by omega,pow_succ,pow_add]
  linear_combination e

/-- 只要 h 整除 n+1，两侧精确阶即强制根的每个周期为 f*h 的倍数。 -/
theorem packed (x : u≠0) (a : 1 ≤ n) (dir : u^n=v)
    (l : Exact (u*v) f) (r : Exact (u/v) h) (d : h ∣ n+1)
    {m : ℕ} (e : u^m=1) : f*h ∣ m := by
  have g : u*v = u^(n+1) := by rw [pow_succ',dir]
  have t : u/v=(u^(n-1))⁻¹ := by
    have i : u*u^(n-1)=v := by rw [← pow_succ',Nat.sub_add_cancel a,dir]
    rw [← i];field_simp
  have k : h ∣ m := by
    rw [← readOrder r,t]
    apply orderOf_dvd_of_pow_eq_one
    rw [inv_pow,← pow_mul,mul_comm,pow_mul,e,one_pow,inv_one]
  obtain ⟨j,hj⟩ := k
  obtain ⟨z,hz⟩ := d
  have b : f ∣ j := by
    rw [← readOrder l,g]
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul,hz,show h*z*j=m*z by rw [hj];ring,pow_mul,e,one_pow]
  rw [hj,mul_comm f]
  exact Nat.mul_dvd_mul_left h b

theorem classes (x : u≠0) (a : 1 ≤ n) (dir : u^n=v)
    (l : Exact (u*v) f) (r : Exact (u/v) h) (d : h ∣ n+1)
    (le : p ≤ n) (hp : p.Prime) (fr : u^p=u ∨ u^p=v) :
    p ≡ 1 [MOD f*h] ∨ p ≡ n [MOD f*h] := by
  rcases fr with t|t
  · left
    symm
    apply (Nat.modEq_iff_dvd' hp.one_lt.le).mpr
    apply packed x a dir l r d
    apply mul_left_cancel₀ x
    rw [← pow_succ',Nat.sub_add_cancel hp.one_lt.le,t,mul_one]
  right
  apply (Nat.modEq_iff_dvd' le).mpr
  apply packed x a dir l r d
  apply mul_left_cancel₀ (pow_ne_zero p x)
  rw [← pow_add,Nat.add_sub_of_le le,dir,t,mul_one]

theorem oneClass {M s b k J : ℕ} (a : 1 < n) (co : n.Coprime M)
    (dirs : ∀ p : ℕ, p.Prime → p ∣ n → p ≡ 1 [MOD M] ∨ p ≡ n [MOD M])
    (small : n < 2^b) (hk : 0<k) (cover : b ≤ J*k)
    (pack : ∀ j < J, j*k < b → Packet n M s b k j 1) : n.Prime := by
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd a.ne'
  have ex := @noDivisor n M s b k J 1 small co hk cover pack
  have u := hp.one_lt
  have l := Nat.le_of_dvd (by omega : 0<n) dv
  rcases l.eq_or_lt with t | t
  · exact t ▸ hp
  rcases dirs p hp dv with h|h
  · exact (ex hp.one_lt t h dv).elim
  have z := (co.of_dvd_left dv).symm
  obtain ⟨y,e⟩ := dv
  have i : 1 < y := by
    by_contra! g
    interval_cases y <;> simp_all
  have j : y<n := by nlinarith
  have r : y ≡ 1 [MOD M] := by
    symm
    apply (Nat.modEq_iff_dvd' i.le).mpr
    apply z.dvd_of_dvd_mul_left
    rw [Nat.mul_sub,mul_one,← e]
    exact (Nat.modEq_iff_dvd' t.le).mp h
  exact (ex i j r ⟨p,e.trans (mul_comm _ _)⟩).elim

end BitRace.DualGate
