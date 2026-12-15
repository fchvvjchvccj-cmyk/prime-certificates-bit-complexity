import RaceRadixBox

/-! 使用严格高度，避免在整除边界丢掉一个单位。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Radix.Band
open Twist.Six
variable {n x y F U V r : ℕ}

def width (F w : ℕ) := (F^6-1)/(7*w)

theorem cell (fp : 0<F) {w : ℕ} (wp : 0<w) :
    F^6≤7*w*(width F w+1) ∧ 7*(width F w*w)<F^6 := by
  unfold width
  have a := Nat.lt_mul_div_succ (F^6-1) (by positivity : 0<7*w)
  have b := Nat.mul_div_le (F^6-1) (7*w)
  have f : 0<F^6 := by positivity
  rw [show 7*((F^6-1)/(7*w)*w)=7*w*((F^6-1)/(7*w)) by ring]
  omega

theorem capture (up : 0<U) (vp : 0<V) (cp : n.Coprime F)
    (gap : 7^7*V^3*U^10<F^21) (r : ℕ) :
    ∃ z : Vec, z≠0 ∧ valid z n F r ∧ weight z U V<(F:ℤ)^6 ∧
      ∀ x y : ℕ, n=x*y → x≤U → y≤V → x ≡ r [MOD F] → poly z n x=0 := by
  have fp : 0<F := by by_contra! h;rw [show F=0 by omega] at gap;simp at gap
  obtain ⟨h0,k0⟩ := cell fp (by positivity : 0<V^2)
  obtain ⟨h1,k1⟩ := cell fp (by positivity : 0<V)
  obtain ⟨h2,k2⟩ := cell fp (by positivity : 0<1)
  obtain ⟨h3,k3⟩ := cell fp (by positivity : 0<U)
  obtain ⟨h4,k4⟩ := cell fp (by positivity : 0<U^2)
  obtain ⟨h5,k5⟩ := cell fp (by positivity : 0<U^3)
  obtain ⟨h6,k6⟩ := cell fp (by positivity : 0<U^4)
  have size : F^21<(width F (V^2)+1)*(width F (V)+1)*(width F (1)+1)*(width F (U)+1)*(width F (U^2)+1)*(width F (U^3)+1)*(width F (U^4)+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=7^7*V^3*U^10)
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right gap (show 0<F^21 by positivity))
    convert (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3) h4) h5) h6) using 1 <;> ring
  have budget : width F (V^2)*V^2+width F V*V+width F 1+width F U*U+
      width F (U^2)*U^2+width F (U^3)*U^3+width F (U^4)*U^4<F^6 := by
    linarith only [k0,k1,k2,k3,k4,k5,k6]
  obtain ⟨z,nz,e,b⟩ := short fp n r size budget
  exact ⟨z,nz,e,b,fun _ _ prod xu yv modx => vanish e modx cp prod xu yv b⟩

end BitRace.OrbitEnd.Joint.SumGate.Radix.Band
