import LucasProfile

/-! 任意二三光滑指数的局部六阶提升及双迹终检。 -/
namespace LucasSmooth
open BitRace.Hidden LucasBraid LucasDelta LucasQuart LucasBlend
variable {K : Type} [Field K] {x u y v : K} {i p n : ℕ}

def Support (i : ℕ) := 0 < i ∧ ∀ q : ℕ, q.Prime → q ∣ i → q ∣ 6

theorem supported (h r : ℕ) : Support (2^h*3^r) := by
  refine ⟨by positivity,fun q pr d => ?_⟩
  rcases pr.dvd_mul.mp d with w|w
  · exact (pr.dvd_of_dvd_pow w).trans (by decide : 2 ∣ 6)
  exact (pr.dvd_of_dvd_pow w).trans (by decide : 3 ∣ 6)

theorem sixth (si : Support i) (two : (2:K)≠0) (three : (3:K)≠0) (m : x*u=1)
    (h : x^i+u^i=1) : orderOf x=(i*6) := by
  have a : x^i*u^i=1 := by rw [←mul_pow,m,one_pow]
  have j : (x^i)^2+1=x^i := by linear_combination x^i*h-a
  have l : (x^i)^3= -1 := by linear_combination (x^i+1)*j
  have e : (x^i)^6=1 := by rw [show 6=3*2 by decide,pow_mul,l];ring
  have z := orderOf_dvd_of_pow_eq_one e
  have b : orderOf (x^i)=6 := by
    have h1 : ¬orderOf (x^i) ∣ 3 := by
      rw [orderOf_dvd_iff_pow_eq_one,l]
      exact fun a => two (by linear_combination -a)
    have h2 : ¬orderOf (x^i) ∣ 2 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      intro q
      have r : x^i=2 := by linear_combination q-j
      rw [r] at q
      exact three (by linear_combination q)
    generalize orderOf (x^i)=d at *
    have s := Nat.le_of_dvd (by decide) z
    interval_cases d <;> norm_num at *
  exact (BitRace.Coupled.restore si.1 si.2).mp b

variable [Fact p.Prime] [CharP K p]

theorem good (si : Support i) (two : (2:K)≠0) (three : (3:K)≠0) (a : x*u=1) (b : y*v=1)
    (s : (x+u)^p=x+u) (t : (y+v)^p=y+v)
    (ok : (x*y)^i+(u*v)^i=1) :
    (i*6) ∣ p*p-1 ∧
    (x^i+u^i+(y^i+v^i)+3≠0 →
      (i*6) ∣ p-1 ∨ (i*6) ∣ p+1) := by
  have ax := flip a s
  have byv := flip b t
  have m : x*y*(u*v)=1 := by rw [mul_mul_mul_comm,a,b,one_mul]
  have eq := sixth si two three m ok
  constructor
  · rw [←eq]
    apply orderOf_dvd_of_pow_eq_one
    have ep : 0<p := (Fact.out : p.Prime).pos
    apply mul_right_cancel₀ (show x*y≠0 by intro h;rw [h,zero_mul] at m;exact zero_ne_one m)
    rw [←pow_succ,Nat.sub_add_cancel (by nlinarith : 1≤p*p),pow_mul,mul_pow,one_mul]
    rcases ax with ⟨r,h⟩|⟨r,h⟩ <;> rcases byv with ⟨z,f⟩|⟨z,f⟩ <;> rw [r,z,mul_pow] <;> first | rw [r,z] | rw [r,f] | rw [h,z] | rw [h,f]
  intro valid
  have other (w : (x*y+u*v)^p=x*v+u*y) : (i*6) ∣ p-1 ∨ (i*6) ∣ p+1 := by
    have e : BitRace.Hidden.D (x*y+u*v) i=1 := by rw [LucasBlend.eval m];exact ok
    have q := congrArg (frobenius K p) e
    rw [mapD,map_one,frobenius_def,w,LucasBlend.eval (show x*v*(u*y)=1 by rw [mul_mul_mul_comm,a,mul_comm v,b,one_mul])] at q
    rw [mul_pow,mul_pow] at ok q
    have aa : x^i*u^i=1 := by rw [←mul_pow,a,one_pow]
    have bb : y^i*v^i=1 := by rw [←mul_pow,b,one_pow]
    obtain ⟨j,k⟩ := pairSum aa bb
    rw [ok,q] at j k
    generalize hx : x^i+u^i=X at j k valid
    generalize hy : y^i+v^i=Y at j k valid
    have d : (X+Y-3)*(X+Y+3)=0 := by linear_combination -2*j-k
    have r := (mul_eq_zero.mp d).resolve_right valid
    have l : (X-1)*(Y-1)=0 := by linear_combination -j-r
    rcases mul_eq_zero.mp l with l|l
    · rw [←sixth si two three a (hx.trans (sub_eq_zero.mp l))]
      exact sign a s
    rw [←sixth si two three b (hy.trans (sub_eq_zero.mp l))]
    exact sign b t
  rw [←eq]
  rcases ax with ⟨r,h⟩|⟨r,h⟩ <;> rcases byv with ⟨z,f⟩|⟨z,f⟩
  · apply sign m;rw [add_pow_char,mul_pow,mul_pow,r,h,z,f]
  · rw [eq];exact other (by rw [add_pow_char,mul_pow,mul_pow,r,h,z,f])
  · rw [eq];exact other (by rw [add_pow_char,mul_pow,mul_pow,r,h,z,f,add_comm])
  apply sign m;rw [add_pow_char,mul_pow,mul_pow,r,h,z,f,add_comm]

theorem mixed (si : Support i) (sh : Profile n ((i*6))) (X Y : ZMod n)
    (ok : conic (BitRace.Hidden.D X i) (BitRace.Hidden.D Y i)=0)
    (vis : BitRace.Hidden.D X i+BitRace.Hidden.D Y i+3≠0) : n.Prime := by
  have d : (i*6) ∣ n+1 := by
    rw [sh.shape];exact dvd_add (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide))
  have gt : 1<n := by have h := sh.big;have e := sh.shape;nlinarith
  let Z := BitRace.Hidden.D X i+BitRace.Hidden.D Y i+3
  have loc (p : ℕ) (pr : p.Prime) (dv : p ∣ n) :
      (i*6) ∣ p*p-1 ∧ (ZMod.castHom dv (ZMod p) Z≠0 → (i*6) ∣ p-1 ∨ (i*6) ∣ p+1) := by
    let : Fact p.Prime := ⟨pr⟩
    let E := AlgebraicClosure (ZMod p)
    let g := (algebraMap (ZMod p) E).comp (ZMod.castHom dv (ZMod p))
    have cp : n.Coprime ((i*6)) :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_right d
    have no := (Nat.Prime.coprime_iff_not_dvd pr).mp (cp.of_dvd_left dv)
    have two : (2:E)≠0 := by
      rw [←Nat.cast_ofNat (R:=E) (n:=2),Ne,CharP.cast_eq_zero_iff E p]
      intro h
      apply no;rw [(Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h]
      exact dvd_mul_of_dvd_right (by decide : 2 ∣ 6) _
    have three : (3:E)≠0 := by
      rw [←Nat.cast_ofNat (R:=E) (n:=3),Ne,CharP.cast_eq_zero_iff E p]
      intro h
      apply no;rw [(Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h]
      exact dvd_mul_of_dvd_right (by decide : 3 ∣ 6) _
    obtain ⟨x,u,a,hx⟩ := roots two (g X)
    obtain ⟨y,v,b,hy⟩ := roots two (g Y)
    have s : (x+u)^p=x+u := by rw [←hx];simp [g,←map_pow,ZMod.pow_card]
    have t : (y+v)^p=y+v := by rw [←hy];simp [g,←map_pow,ZMod.pow_card]
    have aa : x^i*u^i=1 := by rw [←mul_pow,a,one_pow]
    have bb : y^i*v^i=1 := by rw [←mul_pow,b,one_pow]
    have e := congrArg g ok
    unfold conic at e
    simp only [map_add,map_sub,map_zero,map_mul,map_pow,map_ofNat,mapD,hx,hy,LucasBlend.eval a,LucasBlend.eval b] at e
    change conic (x^i+u^i) (y^i+v^i)=0 at e
    rw [factor aa bb] at e
    suffices (i*6) ∣ p*p-1 ∧ (g Z≠0 → (i*6) ∣ p-1 ∨ (i*6) ∣ p+1) from
      ⟨this.1,fun h => this.2 (by intro w;apply h;apply (algebraMap (ZMod p) E).injective;rw [map_zero];exact w)⟩
    simp only [Z,map_add,map_ofNat,mapD,hx,hy,LucasBlend.eval a,LucasBlend.eval b]
    rcases mul_eq_zero.mp e with f|f
    · apply good si two three a b s t
      rw [mul_pow,mul_pow];exact sub_eq_zero.mp f
    rw [add_comm (y^i)]
    apply good si two three a (show v*y=1 by rw [mul_comm,b]) s (by rw [add_comm];exact t)
    rw [mul_pow,mul_pow];exact sub_eq_zero.mp f
  have flat (p : ℕ) (pr : p.Prime) (dv : p ∣ n) : n.factorization p≤1 := by
    by_contra! bad
    have u := (pr.pow_dvd_iff_le_factorization (n:=n) (by omega)).mpr
      (show 2≤n.factorization p by omega)
    rw [sq] at u
    have h := pr.one_lt
    exact LucasSmooth.exclude sh (by nlinarith) u ((Nat.modEq_iff_dvd' (by nlinarith : 1≤p*p)).mpr (loc p pr dv).1).symm
  let : NeZero n := ⟨by omega⟩
  have v : ¬ n ∣ Z.val^1 := by
    rw [pow_one,←ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val];exact vis
  obtain ⟨p,pr,dv,nz⟩ := (LucasPivot.radical gt flat Z.val).mp v
  have h : ZMod.castHom dv (ZMod p) Z≠0 := by
    rw [←ZMod.natCast_zmod_val Z,map_natCast,ne_eq,ZMod.natCast_eq_zero_iff];exact nz
  exact LucasSmooth.close sh pr dv ((loc p pr dv).2 h)

end LucasSmooth
