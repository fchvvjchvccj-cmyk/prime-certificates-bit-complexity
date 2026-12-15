import LucasSeedQuart

/-! 混合频率公式。用二倍半迹陈述，保留特征二和零因子。 -/
namespace LucasBlend
open BitRace.Hidden LucasBraid LucasDelta LucasTwoGate
variable {R : Type} [CommRing R]

def nine (t : R) : R :=
  let r := t^2
  let s := r^2
  t*((16*s-18*r)^2+108*s-120*r+9)

theorem nine_eq (t : R) : 2*nine t = D (2*t) 9 := by
  simp only [nine,D]
  ring

theorem split (t : R) :
    4*(16*(t^2)^2-18*t^2)^2 =
    4*D (2*t) 8-4*D (2*t) 6-23*D (2*t) 4+8*D (2*t) 2+46 := by
  simp only [D]
  ring

theorem eval {K : Type} [Field K] {x u : K} (m : x*u=1) (i : ℕ) :
    D (x+u) i=x^i+u^i := by
  have h := evalTimes m i 1
  simpa [timesD] using h

theorem compose (t : R) (a b : ℕ) : D (D t a) b=D t (a*b) := by
  let P := Polynomial ℤ
  let F := FractionRing P
  let E := AlgebraicClosure F
  let g := (algebraMap F E).comp (algebraMap P F)
  have inj : Function.Injective g := (algebraMap F E).injective.comp (IsFractionRing.injective P F)
  let X : P := Polynomial.X
  have eq : D (D X a) b=D X (a*b) := by
    apply inj
    rw [mapD,mapD,mapD]
    obtain ⟨x,u,m,hx⟩ := roots (by norm_num : (2:E)≠0) (g X)
    rw [hx,eval m,eval (show x^a*u^a=1 by rw [←mul_pow,m,one_pow]),eval m,pow_mul,pow_mul]
  have w := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) t) eq
  rw [mapD,mapD,mapD] at w
  simpa [X,Polynomial.eval₂RingHom] using w

def block (t : R) : R := 2*(2*(nine t)^2-1)^2-1

theorem run (t : R) (i : ℕ) : 2*(block^[i] t)=D (2*t) (36^i) := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ,← compose,← ih]
    generalize block^[i] t=z
    rw [show (36:ℕ)=9*4 by decide,← compose,← nine_eq]
    simp only [block,D]
    ring

theorem replay (t : R) (H r : ℕ) (e : H=6*r) :
    D (D t (H^3)) r=D t (H^3*r) ∧ D (D t H) r=D t (H*r) ∧
      (H^3*r+H*r)*6=H^4+H^2 := by
  rw [compose,compose,e]
  exact ⟨rfl,rfl,by ring⟩

end LucasBlend
