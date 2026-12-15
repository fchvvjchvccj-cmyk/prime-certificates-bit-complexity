import LucasSpanJac

/-! 从指数余类和整数式开始，不外给 Profile 或 13 的逆元。 -/
namespace LucasSpan
open BitRace.Hidden LucasSmooth LucasRay
variable {n j r : ℕ}

def seed (n : ℕ) := ((if n%13=11 then 6 else 11)*n-1)/13

theorem input (s : n%13=11 ∨ n%13=6) : 13*(seed n:ZMod n)= -1 := by
  let c : ℕ := if n%13=11 then 6 else 11
  have e : 13*seed n+1=c*n := by
    unfold seed c
    split <;> omega
  have b := congrArg (Nat.cast : ℕ → ZMod n) e
  push_cast at b
  rw [ZMod.natCast_self,mul_zero] at b
  exact eq_neg_of_add_eq_zero_left b

theorem residues (s : j%6=2 ∨ j%6=4 ∨ j%6=5) (sh : n+1=(6^j)^4+(6^j)^2) :
    n%13=11 ∨ n%13=6 := by
  have f : 6^j ≡ 6^(j%6)*12^(j/6) [MOD 13] := by
    have v : 6^6 ≡ 12 [MOD 13] := by decide
    calc
      _ = 6^(j%6+6*(j/6)) := by rw [Nat.mod_add_div]
      _ ≡ _ [MOD 13] := by
        rw [pow_add,pow_mul]
        exact (v.pow (j/6)).mul_left _
  have u : (6^j)^2 ≡ (6^(j%6))^2 [MOD 13] := by
    refine (f.pow 2).trans ?_
    rw [mul_pow,←pow_mul 12,mul_comm (j/6),pow_mul 12]
    have a := (show 12^2 ≡ 1 [MOD 13] by decide).pow (j/6)
    rw [one_pow] at a
    simpa using a.mul_left ((6^(j%6))^2)
  have t : (n+1)%13 = (((6^(j%6))^2)^2+(6^(j%6))^2)%13 := by
    rw [sh,show (6^j)^4=((6^j)^2)^2 by ring]
    exact (u.pow 2).add u
  rcases s with e|e|e <;> rw [e] at t <;> norm_num at t <;> omega

theorem family (lo : 2≤j) (s : j%6=2 ∨ j%6=4 ∨ j%6=5) (sh : n+1=(6^j)^4+(6^j)^2)
    (low : 6^j ∣ r*6) (high : r*6 ∣ (6^j)^2) :
    (n.Prime ↔ D (D (seed n:ZMod n) ((6^j)^2/(r*6)*((6^j)^2+1))) r=1) ∧
    (n.Prime ↔ ∃ x : ZMod n, D x r=1) := by
  have d : 36 ∣ 6^j := pow_dvd_pow 6 lo
  have h := Nat.le_of_dvd (by positivity : 0<6^j) d
  have p : Profile n (6^j) :=
    ⟨by omega,dvd_trans (by decide : 4 ∣ 36) d,
     ⟨j,j,by rw [←mul_pow];rfl⟩,by omega,sh⟩
  have b := residues s sh
  obtain ⟨gen,check⟩ := criterion p (dvd_trans (by decide : 6 ∣ 36) d)
    low high b _ (input b)
  exact ⟨⟨gen,check _⟩,⟨fun pr => ⟨_,gen pr⟩,fun ⟨x,m⟩ => check x m⟩⟩

theorem quotient {A : Type} [CommRing A] (w v x y : A) (p : w*v=1) (a : w+v= -1)
    (three : IsUnit (3:A)) (gate : test y 1 r=0) (pos : 0<r) (trace : (2-x)*norm y=3) :
    IsUnit (y+w) ∧ IsUnit (y+v) ∧
    ∀ u t : A, u*(y+v)=y+w → t*(y+w)=y+v → u*t=1 ∧ u+t=x ∧ u^r= -w := by
  have hu := unitY three pos gate
  have h : (y+w)*(y+v)=norm y := by unfold norm;linear_combination y*a+p
  have h' : IsUnit ((y+w)*(y+v)) := h.symm ▸ hu
  have l := isUnit_of_mul_isUnit_left h'
  have k := isUnit_of_mul_isUnit_right h'
  refine ⟨l,k,fun u t q z => ⟨l.mul_right_cancel ?_,hu.mul_right_cancel ?_,(k.pow r).mul_right_cancel ?_⟩⟩
  · rw [mul_assoc,z,q,one_mul]
  · have m : (y+w)^2+(y+v)^2=2*norm y-3 := by
      unfold norm
      linear_combination (2*y+w+v-1)*a-2*p
    rw [←h] at m trace ⊢
    linear_combination (y+w)*q+(y+v)*z+m+trace
  · have e := LucasRay.eval w v p a y 1 r
    rw [gate,mul_zero,one_mul,one_mul] at e
    rw [←mul_pow,q]
    linear_combination -e

end LucasSpan
