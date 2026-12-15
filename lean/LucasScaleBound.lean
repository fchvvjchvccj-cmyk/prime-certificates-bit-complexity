import LucasPi
/-! 作用于三循环模的伴随，下界允许任意负指数。 -/
namespace LucasScaleBound
variable {G : Type*} [AddCommGroup G] (s : G →+ G)
def act (a b c : ℤ) (x : G) := a • x + b • s x + c • s (s x)
def height (a b c : ℤ) := a^2+b^2+c^2-a*b-b*c-c*a

theorem dual (cyc : ∀ x, s (s (s x)) = x) (a b c : ℤ) (x : G) :
    act s a c b (act s a b c x) =
      height a b c • x + (a*b+b*c+c*a) • LucasPi.norm s x := by
  simp only [act,height,LucasPi.norm,map_add,map_zsmul,cyc,smul_add,add_smul,sub_smul,
    mul_smul,sq]
  simp only [←mul_smul]
  simp only [mul_comm b a,mul_comm c b,mul_comm c a]
  abel

theorem lower (cyc : ∀ x, s (s (s x)) = x) (a b c : ℤ) (x : G) (k : ℕ)
    (h : LucasPi.norm s x = 0) (o : addOrderOf x = 7^(k+1))
    (pass : (7:ℤ) • act s a b c x = 0) (nz : act s a b c x ≠ 0) :
    (7:ℤ)^k ∣ height a b c ∧ 0 < height a b c := by
  have e := congrArg (act s a c b) pass
  have same (y : G) : act s a c b ((7:ℤ) • y) = (7:ℤ) • act s a c b y := by
    simp only [act,map_zsmul,smul_add,←mul_smul,mul_comm (7:ℤ)]
  rw [same,dual s cyc,h,smul_zero,add_zero,←mul_smul] at e
  have f : act s a c b (0:G) = 0 := by simp [act]
  rw [f] at e
  have k0 : 0 ≤ height a b c := by
    unfold height; nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  have p : (7*(height a b c).toNat) • x = 0 := by
    rw [←natCast_zsmul,Nat.cast_mul,Int.toNat_of_nonneg k0];exact e
  have g := LucasPi.optimal k _ o p
  refine ⟨?_,?_⟩
  · have t := Int.ofNat_dvd.mpr g
    rw [Int.toNat_of_nonneg k0] at t
    exact_mod_cast t
  by_contra! z
  unfold height at z
  have w : (a-b)^2+(b-c)^2+(c-a)^2 ≤ 0 := by linarith
  have u : a=b := by nlinarith [sq_nonneg (b-c),sq_nonneg (c-a)]
  have v : b=c := by nlinarith [sq_nonneg (a-b),sq_nonneg (c-a)]
  apply nz
  rw [u,v,act,←smul_add,←smul_add]
  exact (congrArg (fun y => c • y) h).trans (smul_zero _)

theorem spiral (a b c : ℤ) :
    height (2*a-c) (2*b-a) (2*c-b) = 7*height a b c ∧
    height (2*a-b) (2*b-c) (2*c-a) = 7*height a b c := by
  unfold height; constructor <;> ring

theorem radial (a b c : ℤ) :
    (a-b)^2+(b-c)^2+(c-a)^2 = 2*height a b c ∧
    3*(a-b)^2 ≤ 4*height a b c := by
  unfold height; constructor
  · ring
  · nlinarith [sq_nonneg (a+b-2*c)]

end LucasScaleBound
