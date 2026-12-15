import LucasSpanLink

/-! 接受集合的等价。逆变换只需固定模二分和伴随项。 -/
namespace LucasSpan
open BitRace.Hidden LucasRay
variable {A : Type} [CommRing A] {x y : A} {k : ℕ}

theorem regular (three : IsUnit (3:A)) (h : D x k=1) :
    IsUnit (2-x) ∧ IsUnit (x+2) ∧ IsUnit (F x k) ∧ (2-x)*(x+2)*F x k^2=3 := by
  have e := disc x k
  rw [h] at e
  have t : (2-x)*(x+2)*F x k^2=3 := by linear_combination e
  have u : IsUnit ((2-x)*(x+2)*F x k^2) := by rw [t];exact three
  have ab := isUnit_of_mul_isUnit_left u
  have sq := isUnit_of_mul_isUnit_right u
  rw [pow_two] at sq
  exact ⟨isUnit_of_mul_isUnit_left ab,isUnit_of_mul_isUnit_right ab,
    isUnit_of_mul_isUnit_left sq,t⟩

theorem reverse (two : IsUnit (2:A)) (three : IsUnit (3:A)) (h : D x k=1)
    (e : 2*y=1-(x+2)*F x k) :
    (2-x)*norm y=3 ∧ test y 1 k=0 := by
  obtain ⟨_,_,_,r⟩ := regular three h
  have t : norm y=(x+2)*F x k^2 := by
    apply (two.pow 2).mul_left_cancel
    unfold norm
    linear_combination (2*y-1-(x+2)*F x k)*e - r
  have m : (2-x)*norm y=3 := by rw [t,←mul_assoc,r]
  have un : IsUnit (norm y) := isUnit_of_mul_isUnit_right (show IsUnit ((2-x)*norm y) by rw [m];exact three)
  refine ⟨m,(orient un two (by linear_combination -m) k).mpr ⟨h,?_⟩⟩
  linear_combination F x k*e+t

theorem forward (two : IsUnit (2:A)) (three : IsUnit (3:A)) (pos : 0<k)
    (h : test y 1 k=0) (r : (2-x)*norm y=3) :
    D x k=1 ∧ 2*y=1-(x+2)*F x k := by
  have un := unitY three pos h
  obtain ⟨a,b⟩ := (orient un two (x:=x) (by linear_combination -r) k).mp h
  refine ⟨a,un.mul_left_cancel ?_⟩
  have t : (x+2)*norm y=(2*y-1)^2 := by unfold norm at *;linear_combination -r
  linear_combination F x k*t+(2*y-1)*b

noncomputable def accepts (k : ℕ) (two : IsUnit (2:A)) (three : IsUnit (3:A)) (pos : 0<k) :
    {x : A // D x k=1} ≃ {y : A // test y 1 k=0} := by
  let f (x : A) := ↑(two.unit⁻¹)*(1-(x+2)*F x k)
  have a (x : A) : 2*f x=1-(x+2)*F x k := by
    unfold f
    rw [←mul_assoc,two.mul_val_inv,one_mul]
  let g (y : {y : A // test y 1 k=0}) : A := 2-3*↑((unitY three pos y.2).unit⁻¹)
  have b (y : {y : A // test y 1 k=0}) : (2-g y)*norm y.val=3 := by
    unfold g
    rw [sub_sub_cancel,mul_assoc,(unitY three pos y.2).val_inv_mul,mul_one]
  refine ⟨fun x => ⟨f x,(reverse two three x.2 (a x)).2⟩,
    fun y => ⟨g y,(forward two three pos y.2 (b y)).1⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    have h := reverse two three x.2 (a x)
    let y : {y : A // test y 1 k=0} := ⟨f x,h.2⟩
    change g y=x.val
    apply (unitY three pos y.2).mul_right_cancel
    have r : (2-x.val)*norm y.val=3 := h.1
    linear_combination r-b y
  · intro y
    apply Subtype.ext
    exact two.mul_left_cancel ((a (g y)).trans (forward two three pos y.2 (b y)).2.symm)

end LucasSpan
