import CubicLink
namespace BitRace.CubicGate.Actual
variable {K : Type*} [Field K] {x y z a b c : K} {n p d : ℕ}

def poly (t : ℕ) (u : K) := u^3-(t:K)*u^2-((t:K)+3)*u-1
def eval (a b c : ℕ) (u : K) := (a:K)+(b:K)*u+(c:K)*u^2

/-- 同一个根的选择同时控制所有二次表示的环元素。 -/
theorem common (p t : ℕ) [Fact p.Prime] [CharP K p]
    (fac : ∀ u : K, poly t u=(u-x)*(u-y)*(u-z)) :
    ∃ v ∈ [x,y,z], ∀ a b c : ℕ, (eval a b c x)^p=eval a b c v := by
  have zero : poly t x=0 := by rw [fac]; simp
  have h := congrArg (frobenius K p) zero
  have hp : poly t (x^p)=0 := by
    unfold poly at *
    simp only [map_sub,map_mul,map_pow,map_add,map_natCast,map_ofNat,map_one,map_zero,
      frobenius_def] at h
    exact h
  rw [fac] at hp
  refine ⟨x^p,?_,?_⟩
  · simpa only [List.mem_cons,List.not_mem_nil,or_false,mul_eq_zero,sub_eq_zero,or_assoc] using hp
  intro i j k
  rw [← frobenius_def]
  simp only [eval,map_add,map_mul,map_natCast,map_pow,frobenius_def]

theorem eqExp (top : a^d=1) (ne : 0<d) {i j : ℕ} (h : a^i=a^j) :
    i ≡ j [MOD orderOf a] := by
  have nz : a≠0 := by intro e; rw [e,zero_pow ne.ne'] at top; exact zero_ne_one top
  rcases le_total i j with lt|lt
  · apply (Nat.modEq_iff_dvd' lt).mpr
    apply orderOf_dvd_of_pow_eq_one
    apply mul_left_cancel₀ (pow_ne_zero i nz)
    rw [← pow_add,Nat.add_sub_of_le lt,mul_one,h]
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' lt).mpr
  apply orderOf_dvd_of_pow_eq_one
  apply mul_left_cancel₀ (pow_ne_zero j nz)
  rw [← pow_add,Nat.add_sub_of_le lt,mul_one,h]

theorem actual (h : a^n=b) (g : b^n=c) (unit : a*b*c=1)
    (fr : a^p=a ∨ a^p=b ∨ a^p=c) :
    orderOf a ∣ phi n ∧ orbit n (orderOf a) p := by
  have t : a^(n^2)=c := by rw [sq,pow_mul,h,g]
  have top : a^(phi n)=1 := by
    rw [phi,pow_add,pow_add,t,h,pow_one,← unit]
    ring
  have pos : 0<phi n := by unfold phi; omega
  refine ⟨orderOf_dvd_of_pow_eq_one top,?_⟩
  rcases fr with f|f|f
  · exact .inl (eqExp top pos (by rwa [pow_one]))
  · exact .inr (.inl (eqExp top pos (f.trans h.symm)))
  exact .inr (.inr (eqExp top pos (f.trans t.symm)))

/-- 任意短指数顶层关系到共同指数的桥。 -/
theorem short {A B M : ℕ} (cp : B.Coprime M) (rel : A ≡ B*n [MOD M])
    (ha : a^M=1) (hb : b^M=1) (e : a^A=b^B) : a^n=b := by
  have same {u : K} (hu : u^M=1) {i j : ℕ} (v : i ≡ j [MOD M]) : u^i=u^j := by
    have z := Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one hu) v
    rw [← pow_mod_orderOf u i, ← pow_mod_orderOf u j]
    exact congrArg (fun k => u^k) z
  have eq : (a^n)^B=b^B := by rw [← pow_mul,mul_comm,← same ha rel,e]
  have inv : ∃ k, B*k ≡ 1 [MOD M] := by
    by_cases hm : M=0
    · rw [hm,Nat.coprime_zero_right] at cp
      exact ⟨1,by rw [cp,mul_one]⟩
    have hp := Nat.totient_pos.mpr (by omega : 0<M)
    refine ⟨B^(M.totient-1),?_⟩
    rw [← pow_succ',Nat.sub_add_cancel hp]
    exact Nat.ModEq.pow_totient cp
  obtain ⟨k,inv⟩ := inv
  have hn : (a^n)^M=1 := by rw [← pow_mul,mul_comm,pow_mul,ha,one_pow]
  have r := congrArg (fun u : K => u^k) eq
  rw [← pow_mul,← pow_mul b B k,same hn inv,same hb inv,pow_one,pow_one] at r
  exact r

/-- 在同一根处同时认证已知部分和非平凡余阶。 -/
theorem partialOrder {F C B : ℕ} (split : phi n=F*C) (fp : 0<F)
    (h : a^n=b) (g : b^n=c) (unit : a*b*c=1)
    (fr : a^p=a ∨ a^p=b ∨ a^p=c)
    (drop : ∀ l : ℕ, l.Prime → l ∣ F → a^(F*C/l) ≠ 1)
    (more : a^F≠1) (roughC : ∀ r : ℕ, r.Prime → r ∣ C → B≤r) :
    orderOf a ∣ phi n ∧ orbit n (orderOf a) p ∧ F ∣ orderOf a ∧ F*B ≤ orderOf a := by
  obtain ⟨hd,ho⟩ := actual h g unit fr
  refine ⟨hd,ho,?_⟩
  rw [split] at hd
  have fd := force hd (fun l pr lf dv => drop l pr lf (orderOf_dvd_iff_pow_eq_one.mp dv))
  have cp : 0<C := Nat.pos_of_mul_pos_left (by rw [← split]; unfold phi; omega : 0<F*C)
  exact ⟨fd,rough cp fp hd fd (fun dv => more (orderOf_dvd_iff_pow_eq_one.mp dv)) roughC⟩

/-- 三个相邻根满足同一分式变换。 -/
theorem factor {t : ℕ} (s : x+y+z=(t:K)) (xy : x*y= -1-x)
    (yz : y*z= -1-y) (zx : z*x= -1-z) :
    x*y*z=1 ∧ ∀ u : K, poly t u=(u-x)*(u-y)*(u-z) := by
  have un : x*y*z=1 := by linear_combination z * xy - zx
  refine ⟨un,?_⟩
  intro u
  unfold poly
  rw [← s]
  linear_combination un - u * xy - u * yz - u * zx

/-- 用 X 作为见证。排除固定点后，顶层等式自动给出非平凡局部阶。 -/
theorem shanks (p t : ℕ) [Fact p.Prime] [CharP K p]
    (s : x+y+z=(t:K)) (xy : x*y= -1-x) (yz : y*z= -1-y) (zx : z*x= -1-z)
    (sep : x≠y) (h : x^n=y) (g : y^n=z) : LocalOrder n p := by
  obtain ⟨un,fac⟩ := factor s xy yz zx
  obtain ⟨v,hv,ev⟩ := common p t fac
  have vp := ev 0 1 0
  simp only [eval,Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,zero_add,add_zero] at vp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  have fr : x^p=x ∨ x^p=y ∨ x^p=z := vp.symm ▸ hv
  obtain ⟨dv,ho⟩ := actual h g un fr
  refine ⟨orderOf x,?_,dv,ho⟩
  have pos : 0<orderOf x := Nat.pos_of_dvd_of_pos dv (by unfold phi; omega)
  by_contra! he
  have e := pow_orderOf_eq_one x
  rw [show orderOf x=1 by omega,pow_one] at e
  apply sep
  rw [← h,e,one_pow]

end BitRace.CubicGate.Actual
