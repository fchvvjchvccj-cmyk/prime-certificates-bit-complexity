import RaceJacCount

/-! 相对类的消去、实子环门、七幂符号和分层余量。 -/
namespace BitRace.Minus

section
variable {G : Type*} [CommGroup G]

theorem cancelReal (c : G →* G) {w r a x : G}
    (ha : c a = a) (hx : w / r = x*a) :
    x / c x = w*c r / (c w*r) := by
  have e : w / r / c (w / r) = x / c x := by
    rw [hx,map_mul,ha]
    exact mul_div_mul_right_eq_div _ _ _
  rw [←e,map_div]
  rw [div_div_div_comm,div_div_eq_mul_div, div_mul_eq_mul_div, ←div_mul_eq_div_div]

theorem cross (c : G →* G) (u v r : G) :
    (u*c r / (c u*r)) / (v*c r / (c v*r)) * (c u*v) = u*c v := by
  rw [div_mul_eq_mul_div, div_eq_iff_eq_mul,div_mul_eq_mul_div,mul_div_assoc',
      div_eq_div_iff_mul_eq_mul]
  ac_rfl

theorem sameSign {u v x y a b s : G} (h : ℕ)
    (hu : u = x / y) (hv : v = a / b)
    (f : x*u^h = s*a) (g : y*(u⁻¹)^h = s*b) :
    u^(2*h+1) = v := by
  have e := congrArg₂ (fun p q : G => p / q) f g
  change x*u^h / (y*(u⁻¹)^h) = s*a / (s*b) at e
  calc
    _ = x*u^h / (y*(u⁻¹)^h) := by
      rw [inv_pow, mul_div_mul_comm, div_inv_eq_mul, ←hu, pow_succ, mul_comm 2 h,
          pow_mul, pow_two, mul_comm u]
    _ = v := by rw [e,hv,mul_div_mul_left_eq_div]

end
section
variable {A : Type*} [CommRing A]

def F (t : A) : ℕ → A
  | 0 => 0
  | 1 => 1
  | k+2 => t*F t (k+1)-F t k

theorem half {t u x y : A} (a : t*u=u^2+1) (b : t*x-y=x*u) (i : ℕ) :
    F t (i+1)*x-F t i*y=x*u^i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [F]
  | one => simpa [F] using b
  | more i l r =>
    rw [show F t (i+2+1) = t*F t (i+2)-F t (i+1) by rw [F]]
    have e : F t (i+2)=t*F t (i+1)-F t i := by rw [F]
    rw [pow_add]
    rw [pow_succ] at r
    linear_combination t*r - l - y*e + x*u^i*a

theorem sevenBase {x : A} (hx : x^3=1) :
    (1+x-x^2)*(2+2*x^2)=4 := by
  linear_combination (2-2*x)*hx

theorem sevenLift {x c : ℤ} (lo : 0 < x) (hi : x < c) :
    (∑ j ∈ Finset.range 7, if 2*(x+(j : ℤ)*c)<7*c then (1 : ℤ) else -1) =
      if 2*x<c then 1 else -1 := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  split_ifs <;> omega

theorem linked {x y : A} (e : x*y ≠ 0) : x ≠ 0 ∧ y ≠ 0 :=
  ⟨fun h => e (by rw [h,zero_mul]), fun h => e (by rw [h,mul_zero])⟩

end

theorem room :
    (4:ℚ)*101/(3*100*10^10) < (12/10^6:ℚ)^2 ∧
    (101:ℚ)/500+12/10^6+49/10^6 < 49000/242501 ∧
    (7:ℚ)/12+1/50000 < 1-1000/2401 ∧
    (4:ℚ)*101/(3*100*10^5) < (37/10000:ℚ)^2 ∧
    (1515:ℚ)/5300+37/10000 < 7400/24745 ∧
    (530:ℚ)/245*(3/4) < 7/2 := by
  norm_num

#print axioms cancelReal
#print axioms cross
#print axioms sameSign
#print axioms half
#print axioms sevenBase
#print axioms sevenLift
#print axioms linked
#print axioms room
end BitRace.Minus
