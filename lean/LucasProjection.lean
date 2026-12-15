import LucasPivot

/-! 射影生成指数、核大小障碍、带重因子的块降阶。 -/
namespace LucasProjection
open BitRace.CubicGate.Actual

theorem kernel (n a b : ℤ) :
    (↑(Int.gcd (n^2+n+1) (a+b*n)) : ℤ) ∣ a^2-a*b+b^2 := by
  have u := Int.gcd_dvd_left (n^2+n+1) (a+b*n)
  have v := Int.gcd_dvd_right (n^2+n+1) (a+b*n)
  rw [show a^2-a*b+b^2 = (a+b*n)*(a-b-b*n)+(n^2+n+1)*b^2 by ring]
  exact dvd_add (dvd_mul_of_dvd_left v _) (dvd_mul_of_dvd_left u _)

theorem value {m n a b x y k : ℕ} (hm : 0 < m)
    (fac : n*n+n+1=k*m) (hx : x*m=n*(a+b)+b) (hy : y*m+a=n*b) :
    x+y*n = k*b := by
  apply Nat.eq_of_mul_eq_mul_right hm
  nlinarith only [hx,congrArg (· * n) hy,congrArg (· * b) fac]

theorem image {G : Type*} [Group G] {m n a b x y k : ℕ} (u : G)
    (hu : orderOf u = n*n+n+1) (hm : 0 < m) (hb : 0 < b) (co : m.Coprime b)
    (fac : n*n+n+1=k*m) (hx : x*m=n*(a+b)+b) (hy : y*m+a=n*b) :
    orderOf (u^x*(u^n)^y) = m := by
  have hk : 0 < k := Nat.pos_of_mul_pos_right (by rw [← fac];omega : 0 < k*m)
  rw [← pow_mul,mul_comm n y,← pow_add,value hm fac hx hy,
      orderOf_pow' u (Nat.mul_pos hk hb).ne',hu,fac,Nat.gcd_mul_left,
      co.gcd_eq_one,mul_one,Nat.mul_div_cancel_left _ hk]

variable {K : Type*} [Field K] {a b c : K} {A B m n p i : ℕ}

/-- 每个降阶检验只需找到一个不相等的相邻比值。
指数方向由块顶层导出，不要求先给出 Frobenius 幂值。 -/
theorem block (hm : m = A*A+A*B+B*B) (pos : 0 < m)
    (co : B.Coprime m) (dir : A ≡ B*n [MOD m])
    (norm : a*b*c=1) (ab : a^A=b^B) (bc : b^A=c^B) (ca : c^A=a^B)
    (lower : ∀ q : ℕ, q.Prime → q ∣ m → ∃ s t : ℕ,
      s ≡ t*n [MOD m/q] ∧ (a^s ≠ b^t ∨ b^s ≠ c^t ∨ c^s ≠ a^t))
    (hi : i < 3) (fr : a^p = (![a,b,c] : Fin 3 → K) ⟨i,hi⟩) :
    orderOf a = m ∧ p ≡ n^i [MOD m] := by
  have ha : a^m=1 := hm.symm ▸ LucasProjective.annihilate norm ab bc
  have hb : b^m=1 := by
    rw [hm]
    exact LucasProjective.annihilate (by rw [show b*c*a=a*b*c by ring,norm]) bc ca
  have hc : c^m=1 := by
    rw [hm]
    exact LucasProjective.annihilate (by rw [show c*a*b=a*b*c by ring,norm]) ca ab
  have h := short co dir ha hb ab
  have g := short co dir hb hc bc
  have j := short co dir hc ha ca
  have ord : orderOf a = m := by
    have e := orderOf_dvd_of_pow_eq_one ha
    refine Nat.dvd_antisymm e (force (C := 1) (by simpa using e) ?_)
    intro q hq dv bad
    rw [mul_one] at bad
    obtain ⟨s,t,rel,ne⟩ := lower q hq dv
    have aux (u v : K) (one : u^(m/q)=1) (link : u^n=v) : u^s=v^t := by
      rw [← link,← pow_mul,mul_comm n t]
      have eq := Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one one) rel
      rw [← pow_mod_orderOf u s,← pow_mod_orderOf u (t*n)]
      exact congrArg (fun k => u^k) eq
    have ua := orderOf_dvd_iff_pow_eq_one.mp bad
    have ub : b^(m/q)=1 := by rw [← h,← pow_mul,mul_comm,pow_mul,ua,one_pow]
    have uc : c^(m/q)=1 := by rw [← g,← pow_mul,mul_comm,pow_mul,ub,one_pow]
    exact ne.elim (fun k => k (aux _ _ ua h))
      (fun r => r.elim (fun k => k (aux _ _ ub g)) (fun k => k (aux _ _ uc j)))
  refine ⟨ord,?_⟩
  rw [← ord]
  apply eqExp ha pos
  rw [fr]
  interval_cases i <;> simp [← g,← h,pow_mul,sq]

end LucasProjection
