import LucasIdeal
import CubicGate

/-! 三次环射影见证在三个几何根上取值后的判据。
验证顶层等式前，无需假定根具有任何阶或幂共轭关系。 -/
namespace LucasProjective
open BitRace.CubicGate
variable {K : Type*} [Field K] {a b c x y z : K} {C D l n p M i : ℕ}

theorem annihilate (norm : a*b*c = 1)
    (top : a^C = b^D) (next : b^C = c^D) :
    a^(C*C + C*D + D*D) = 1 := by
  calc
    _ = c^(D*D)*b^(D*D)*a^(D*D) := by
      have h : a^(C*C) = c^(D*D) := by
        rw [pow_mul,top,← pow_mul,mul_comm D C,pow_mul,next,pow_mul]
      rw [pow_add,pow_add,h,pow_mul a C D,top,pow_mul b D D]
    _ = (a*b*c)^(D*D) := by rw [mul_pow,mul_pow];ring
    _ = 1 := by rw [norm,one_pow]

private theorem exponent (nz : a ≠ 0) (ord : orderOf a = l)
    (e : a^p = a^n) : p ≡ n [MOD l] := by
  let u := Units.mk0 a nz
  have eq : u^p = u^n := Units.ext (by simpa [u] using e)
  have h := pow_eq_pow_iff_modEq.mp eq
  rw [← orderOf_units] at h
  simpa [u,ord] using h

theorem residue [Fact l.Prime] (hl : l = C*C+C*D+D*D)
    (co : D.Coprime l) (dir : D*n ≡ C [MOD l])
    (norm : a*b*c = 1) (ab : a^C = b^D) (bc : b^C = c^D)
    (ca : c^C = a^D) (distinct : a ≠ 1)
    (hi : i < 3) (frob : a^p = (![a,b,c] : Fin 3 → K) ⟨i,hi⟩) :
    p ≡ n^i [MOD l] := by
  have ha : a^l = 1 := hl.symm ▸ annihilate norm ab bc
  have hb : b^l = 1 := by
    rw [hl]
    exact annihilate (by rw [show b*c*a = a*b*c by ring,norm]) bc ca
  have hc : c^l = 1 := by
    rw [hl]
    exact annihilate (by rw [show c*a*b = a*b*c by ring,norm]) ca ab
  have nz : a ≠ 0 := by intro e; simp [e] at norm
  have ord := orderOf_eq_prime ha distinct
  have h : b = a^n := by
    apply sub_eq_zero.mp
    apply (LucasIdeal.power hb (show (a^n)^l = 1 by rw [← pow_mul,mul_comm,pow_mul,ha,one_pow]) co).zero.mp
    apply sub_eq_zero.mpr
    rw [← ab,← pow_mul,mul_comm n D]
    exact (LucasIdeal.conjugate ha (σw := a^D) rfl
      (show 0+n*D ≡ C [MOD l] by rw [zero_add,mul_comm];exact dir) |>.symm.trans
        (by rw [pow_zero,one_mul,← pow_mul]))
  have j : c = b^n := by
    apply sub_eq_zero.mp
    apply (LucasIdeal.power hc (show (b^n)^l = 1 by rw [← pow_mul,mul_comm,pow_mul,hb,one_pow]) co).zero.mp
    apply sub_eq_zero.mpr
    rw [← bc,← pow_mul,mul_comm n D]
    have e := LucasIdeal.conjugate hb (σw := b^D) rfl
      (show 0+n*D ≡ C [MOD l] by rw [zero_add,mul_comm];exact dir)
    rw [pow_zero,one_mul,← pow_mul] at e
    exact e.symm
  apply exponent nz ord
  rw [frob]
  interval_cases i <;> simp [j,h,pow_mul,sq]

/-- 非恒定射影点可循环换位到 x ≠ y。三个二阶子式会自动排除零坐标。 -/
theorem chart [Fact l.Prime] (hl : l = C*C+C*D+D*D)
    (hC : 0 < C) (co : D.Coprime l) (dir : D*n ≡ C [MOD l])
    (ne : x ≠ y) (f : x^C*z^D = y^C*y^D) (g : y^C*x^D = z^C*z^D)
    (h : z^C*y^D = x^C*x^D)
    (hi : i < 3) (frob : (x/y)^p = (![x/y,y/z,z/x] : Fin 3 → K) ⟨i,hi⟩) :
    p ≡ n^i [MOD l] := by
  have all (u v w : K) (e : u^C*w^D = v^C*v^D) (hu : u = 0) : v = 0 := by
    by_contra hv
    rw [hu,zero_pow hC.ne',zero_mul] at e
    exact (mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hv)) e.symm
  have hx : x ≠ 0 := fun e => ne (e.trans (all _ _ _ f e).symm)
  have hz : z ≠ 0 := fun e => hx (all _ _ _ h e)
  have hy : y ≠ 0 := fun e => hz (all _ _ _ g e)
  refine residue hl co dir ?_ ?_ ?_ ?_ (mt (div_eq_one_iff_eq hy).mp ne) hi frob
  · field_simp
  · rw [div_pow,div_pow,div_eq_div_iff (pow_ne_zero _ hy) (pow_ne_zero _ hz)]
    exact f.trans (mul_comm _ _)
  · rw [div_pow,div_pow,div_eq_div_iff (pow_ne_zero _ hz) (pow_ne_zero _ hx)]
    exact g.trans (mul_comm _ _)
  · rw [div_pow,div_pow,div_eq_div_iff (pow_ne_zero _ hx) (pow_ne_zero _ hy)]
    exact h.trans (mul_comm _ _)

/-- 指数 i 在全体模数上共用。不能把存在量词移入每个素数的局部测试。 -/
theorem synchronize (P : Finset ℕ) (hp : ∀ l ∈ P, Nat.Prime l)
    (hi : i < 3) (ok : ∀ l ∈ P, p ≡ n^i [MOD l]) :
    orbit n (∏ l ∈ P, l) p := by
  have he : p ≡ n^i [MOD ∏ l ∈ P, l] := by
    induction P using Finset.induction_on with
    | empty => simp [Nat.ModEq,Nat.mod_one]
    | @insert r P hr ih =>
      have pr := hp r (Finset.mem_insert_self _ _)
      have co : r.Coprime (∏ l ∈ P, l) := by
        apply Nat.Coprime.prod_right
        intro s hs
        exact (Nat.coprime_primes pr (hp s (Finset.mem_insert_of_mem hs))).mpr
          (by intro h;exact hr (h.symm ▸ hs))
      rw [Finset.prod_insert hr,← Nat.modEq_and_modEq_iff_modEq_mul co]
      exact ⟨ok r (Finset.mem_insert_self _ _),
        ih (fun l h => hp l (Finset.mem_insert_of_mem h))
          (fun l h => ok l (Finset.mem_insert_of_mem h))⟩
  unfold orbit
  interval_cases i
  · exact Or.inl (by simpa using he)
  · exact Or.inr (Or.inl (by simpa using he))
  · exact Or.inr (Or.inr he)

/-- 从一份共同定向的几何根数据接到三次判别式终检。 -/
theorem conclude {A B inv : ℕ} (P : Finset ℕ) (fac : M = ∏ l ∈ P, l)
    (hp : ∀ l ∈ P, Nat.Prime l) (pr : p.Prime) (div : p ∣ n)
    (hi : i < 3)
    (points : ∀ l ∈ P, ∃ (C D : ℕ) (x y z : K),
      l = C*C+C*D+D*D ∧ 0 < C ∧ D.Coprime l ∧ D*n ≡ C [MOD l] ∧ x ≠ y ∧
      x^C*z^D = y^C*y^D ∧ y^C*x^D = z^C*z^D ∧ z^C*y^D = x^C*x^D ∧
      (x/y)^p = (![x/y,y/z,z/x] : Fin 3 → K) ⟨i,hi⟩)
    (hn : 1<n) (hm : 1<M) (hc : n.Coprime M) (h3 : n^3 ≡ 1 [MOD M])
    (hab : 2 ≤ A+B) (h : (A+B)*n<M^3) (hr : B*n ≡ A [MOD M])
    (tiny : ¬ (n%M ∣ n)) (tiny' : ¬ (n^2%M ∣ n))
    (hit : inv*n^2 ≡ 1 [MOD M^2])
    (test : clear n A B ((A+B*n)%(M^2)))
    (test' : clear n 1 1 ((inv*(n+(n^2)^2))%(M^2))) : n.Prime := by
  apply sound hn hm hc h3 hab h hr tiny tiny' inv hit test test'
  refine ⟨p,pr,div,?_⟩
  rw [fac]
  apply synchronize P hp hi
  intro l hl
  let _ : Fact l.Prime := ⟨hp l hl⟩
  obtain ⟨C,D,x,y,z,eq,pos,co,dir,ne,f,g,k,fr⟩ := points l hl
  exact chart eq pos co dir ne f g k hi fr

end LucasProjective
