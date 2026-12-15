import HiddenEnd

/-! 末层选择器。二、三层误差在有限维格的分数中显式保留。 -/
namespace BitRace.Hidden

def select {K : Type*} [Field K] (y z v : K) : K := z+(2-y-y^2)/3*(v-z)

theorem keep {K : Type*} [Field K] (z v : K) : select 1 z v=z := by
  simp [select,show (2:K)-1-1=0 by ring]

theorem replaceLast {K : Type*} [Field K] (three : (3:K) ≠ 0)
    {y : K} (z v : K) (hy : y^2+y+1=0) : select y z v=v := by
  unfold select
  rw [show 2-y-y^2=3 by linear_combination -hy,div_self three]
  ring

theorem finitePenalty {c u r m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    2*r*u - c*(m*r)*(m*r+1)/(m*(m+1)) =
      u^2/c-c*((r-u/c)^2 + r*(1-r)/(m+1)) := by
  field_simp
  ring

theorem loss25 (x : ℝ) (endp : x ≤ 3/10) :
    56*(1-x)+306*x ≤ 131 := by linarith

theorem commonBlock {K : Type*} [CommRing K] {z w : K} (sq : w^2=0) (j : ℕ) :
    (z+w)^ (j+1) = z^(j+1)+(j+1:ℕ)*z^j*w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,ih]
    push_cast
    rw [pow_succ z (j+1),pow_succ z j]
    linear_combination ((j:K)+1)*z^j*sq

def smooth {K : Type*} [CommRing K] (x : K) := x^4*(35-84*x+70*x^2-20*x^3)

theorem complement {K : Type*} [CommRing K] (x : K) : smooth x+smooth (1-x)=1 := by
  unfold smooth
  ring

theorem liftSelector {K : Type*} [CommRing K] (x : K) :
    (x^4=0 → smooth x=0) ∧ ((1-x)^4=0 → smooth x=1) := by
  constructor
  · intro h; unfold smooth; rw [h,zero_mul]
  · intro h
    have z : smooth (1-x)=0 := by unfold smooth; rw [h,zero_mul]
    simpa only [z,add_zero] using complement x

theorem truncated {K : Type*} [CommRing K] {w : K} (nil : w^4=0) (j : ℕ) :
    6*(1+w)^j = 6+6*j*w+3*(j:K)*(j-1)*w^2+(j:K)*(j-1)*(j-2)*w^3 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    push_cast
    linear_combination (1+w)*ih+(j:K)*(j-1)*(j-2)*nil

end BitRace.Hidden
