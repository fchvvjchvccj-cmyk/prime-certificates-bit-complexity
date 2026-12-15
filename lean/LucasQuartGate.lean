import LucasQuartMix
namespace LucasQuart
open LucasBraid LucasTwoGate
variable {i n p : ℕ}

theorem mixed (sh : Shape n (target i)) (X Y : ZMod n)
    (ok : conic (timesD X 2 (i+1)) (timesD Y 2 (i+1))=0)
    (vis : timesD X 2 (i+1)+timesD Y 2 (i+1)+3≠0) : n.Prime := by
  have d : target i ∣ n+1 := by
    rw [sh.shape];exact dvd_add (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide))
  have gt : 1<n := by have h := sh.big;have e := sh.shape;nlinarith
  let Z := timesD X 2 (i+1)+timesD Y 2 (i+1)+3
  have loc (p : ℕ) (pr : p.Prime) (dv : p ∣ n) :
      target i ∣ p*p-1 ∧ (ZMod.castHom dv (ZMod p) Z≠0 → target i ∣ p-1 ∨ target i ∣ p+1) := by
    let : Fact p.Prime := ⟨pr⟩
    let E := AlgebraicClosure (ZMod p)
    let g := (algebraMap (ZMod p) E).comp (ZMod.castHom dv (ZMod p))
    have cp : n.Coprime (target i) :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_right d
    have no := (Nat.Prime.coprime_iff_not_dvd pr).mp (cp.of_dvd_left dv)
    have two : (2:E)≠0 := by
      rw [←Nat.cast_ofNat (R:=E) (n:=2),Ne,CharP.cast_eq_zero_iff E p]
      intro h
      apply no;rw [(Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h,target]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have three : (3:E)≠0 := by
      rw [←Nat.cast_ofNat (R:=E) (n:=3),Ne,CharP.cast_eq_zero_iff E p]
      intro h
      apply no;rw [(Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h,target]
      exact dvd_mul_right ..
    obtain ⟨x,u,a,hx⟩ := roots two (g X)
    obtain ⟨y,v,b,hy⟩ := roots two (g Y)
    have s : (x+u)^p=x+u := by rw [←hx];simp [g,←map_pow,ZMod.pow_card]
    have t : (y+v)^p=y+v := by rw [←hy];simp [g,←map_pow,ZMod.pow_card]
    have aa : x^(2^(i+1))*u^(2^(i+1))=1 := by rw [←mul_pow,a,one_pow]
    have bb : y^(2^(i+1))*v^(2^(i+1))=1 := by rw [←mul_pow,b,one_pow]
    have e := congrArg g ok
    unfold conic at e
    simp only [map_add,map_sub,map_zero,map_mul,map_pow,map_ofNat,mapTimes,hx,hy,evalTimes a,evalTimes b] at e
    change conic (x^(2^(i+1))+u^(2^(i+1))) (y^(2^(i+1))+v^(2^(i+1)))=0 at e
    rw [factor aa bb] at e
    suffices target i ∣ p*p-1 ∧ (g Z≠0 → target i ∣ p-1 ∨ target i ∣ p+1) from
      ⟨this.1,fun h => this.2 (by intro w;apply h;apply (algebraMap (ZMod p) E).injective;rw [map_zero];exact w)⟩
    simp only [Z,map_add,map_ofNat,mapTimes,hx,hy,evalTimes a,evalTimes b]
    rcases mul_eq_zero.mp e with f|f
    · apply good two three a b s t
      rw [mul_pow,mul_pow];exact sub_eq_zero.mp f
    rw [add_comm (y^(2^(i+1)))]
    apply good two three a (show v*y=1 by rw [mul_comm,b]) s (by rw [add_comm];exact t)
    rw [mul_pow,mul_pow];exact sub_eq_zero.mp f
  have flat (p : ℕ) (pr : p.Prime) (dv : p ∣ n) : n.factorization p≤1 := by
    by_contra! bad
    have u := (pr.pow_dvd_iff_le_factorization (n:=n) (by omega)).mpr
      (show 2≤n.factorization p by omega)
    rw [sq] at u
    have h := pr.one_lt
    exact exclude sh (by nlinarith) u ((Nat.modEq_iff_dvd' (by nlinarith : 1≤p*p)).mpr (loc p pr dv).1).symm
  let : NeZero n := ⟨by omega⟩
  have v : ¬ n ∣ Z.val^1 := by
    rw [pow_one,←ZMod.natCast_eq_zero_iff,ZMod.natCast_zmod_val];exact vis
  obtain ⟨p,pr,dv,nz⟩ := (LucasPivot.radical gt flat Z.val).mp v
  have h : ZMod.castHom dv (ZMod p) Z≠0 := by
    rw [←ZMod.natCast_zmod_val Z,map_natCast,ne_eq,ZMod.natCast_eq_zero_iff];exact nz
  exact close sh pr dv ((loc p pr dv).2 h)

end LucasQuart
