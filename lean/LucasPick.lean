import LucasMerge

/-! 符号选择子。从三个实迹中取恰好一个负号分量的原始迹。 -/
namespace LucasPick
variable {K : Type} [Field K] {a b c x y z : K}

def choose (a b c x y z : K) := ((1+a)*y+(1+b)*z+(1+c)*x)/2

theorem rotate (two : (2:K)≠0) (ha : a^2=1) (hb : b^2=1) (hc : c^2=1)
    (h : a+b+c= -1) (x y z : K) :
    (a=1 ∧ b= -1 ∧ c= -1 ∧ choose a b c x y z=y) ∨
    (a= -1 ∧ b=1 ∧ c= -1 ∧ choose a b c x y z=z) ∨
    (a= -1 ∧ b= -1 ∧ c=1 ∧ choose a b c x y z=x) := by
  rcases sq_eq_one_iff.mp ha with rfl|rfl <;> rcases sq_eq_one_iff.mp hb with rfl|rfl <;>
    rcases sq_eq_one_iff.mp hc with rfl|rfl
  all_goals first
    | exfalso;apply two;linear_combination h
    | exfalso;apply two;linear_combination -h
    | exfalso;apply pow_ne_zero 2 two;linear_combination h
    | left;refine ⟨rfl,rfl,rfl,?_⟩;unfold choose;field_simp;ring
    | right;left;refine ⟨rfl,rfl,rfl,?_⟩;unfold choose;field_simp;ring
    | right;right;refine ⟨rfl,rfl,rfl,?_⟩;unfold choose;field_simp;ring

theorem full {u : K} (s k : ℕ) (two : (2:K)≠0)
    (neg : (u^(7^(k+1)))^(2^s)= -1) (odd : orderOf (u^(2^(s+1)))=7^(k+1)) :
    orderOf u=2^(s+1)*7^(k+1) := by
  have even := LucasSurface.flipped two _ s neg
  have a : u^(2^(s+1)*7^(k+1))=1 := by
    rw [pow_mul,←odd,pow_orderOf_eq_one]
  have b : 2^(s+1)*7^(k+1) ∣ orderOf u := by
    apply LucasOneGap.joinOrders odd even <;> rw [pow_right_comm,pow_orderOf_eq_one,one_pow]
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one a) b

theorem ratio {a : K} (ne : a≠0) (e : a≠ -1) :
    2+a+a⁻¹≠0 := by
  intro h
  apply e
  have r : (a+1)^2=0 := by linear_combination a*h - inv_mul_cancel₀ ne
  exact eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero r)

theorem rotateCost (a b c : ℤ) :
    3*a-2*b-c ≡ 4*(-a-4*b-2*c) [ZMOD 7] := by
  rw [Int.modEq_iff_dvd]; exact ⟨-a-2*b-c,by ring⟩

end LucasPick
