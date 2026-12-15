import RaceDuoPair

/-! 同一平方根给两枚元素同一方向，分裂时无需假设整个二次商环为域。 -/
namespace BitRace.Duo
variable {p n : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
theorem twin (u : K) (sq : (u^2)^p=u^2) : u^p=u ∨ u^p= -u := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rwa [pow_right_comm]

theorem lanes {a b c d u : K} (sq : (u^2)^p=u^2)
    (ha : a^p=a) (hb : b^p=b) (hc : c^p=c) (hd : d^p=d)
    (h : (a+b*u)^n=a-b*u) (g : (c+d*u)^n=c-d*u) :
    ((a+b*u)^p=a+b*u ∧ (c+d*u)^p=c+d*u) ∨
    ((a+b*u)^p=(a+b*u)^n ∧ (c+d*u)^p=(c+d*u)^n) := by
  rw [h,g,add_pow_char,add_pow_char,mul_pow,mul_pow,ha,hb,hc,hd]
  rcases twin u sq with r|r
  · exact Or.inl (by rw [r];simp)
  · right;rw [r];constructor <;> ring

def step {R : Type*} [CommRing R] (d : R) (x y : R × R) : R × R :=
  (x.1*y.1-d*x.2*y.2,x.1*y.2+x.2*y.1)

def liftBit {R : Type*} [CommRing R] (d : R) (x : R × R) : ℕ → R × R
  | 0 => (1,0)
  | i+1 => step d (liftBit d x i) x

theorem atRoot {R : Type*} [CommRing R] (f : R →+* K)
    (d : R) (x : R × R) (u : K) (eq : u^2= -f d) (k : ℕ) :
    (f x.1 + f x.2*u)^k = f (liftBit d x k).1 + f (liftBit d x k).2*u := by
  induction k with
  | zero => simp [liftBit]
  | succ k ih =>
    rw [pow_succ,ih,liftBit,step]
    simp only [map_add,map_sub,map_mul]
    linear_combination f (liftBit d x k).2 * f x.2 * eq

end BitRace.Duo
