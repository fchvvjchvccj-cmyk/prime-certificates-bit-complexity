import RaceHexBarrier

/-! 在六坐标整数群环内证明消去格生成式以及互补相乘。 -/
namespace BitRace.Hex
open Finset

def unit (z : ℤ) : V := ![z,0,0,0,0,0]

def tail (n : ℕ) (v : V) : V :=
  let x : ℤ := n
  ![v 1+x*v 2+x^2*v 3+x^3*v 4+x^4*v 5,
    v 2+x*v 3+x^2*v 4+x^3*v 5,v 3+x*v 4+x^2*v 5,v 4+x*v 5,v 5,0]

theorem decompose (n : ℕ) (v : V) :
    unit (ev n v)=v+mix (rel n) (tail n v) := by
  funext i
  fin_cases i <;> norm_num [ev,unit,tail,mix,rot,rel,sum_apply,Fin.sum_univ_succ,Fin.sub_def] <;> ring

theorem generate {n m : ℕ} {v : V} (d : (m:ℤ) ∣ ev n v) :
    ∃ t : ℤ, ∃ w : V, v=t • con m+mix (rel n) w := by
  obtain ⟨t,e⟩ := d
  have g := decompose n v
  rw [e,show unit ((m:ℤ)*t)=t • con m by
    funext i;fin_cases i <;> simp [unit,con,mul_comm]] at g
  refine ⟨t,-tail n v,?_⟩
  rw [show mix (rel n) (-tail n v)= -mix (rel n) (tail n v) by
    simp [mix,Finset.sum_neg_distrib],g,add_neg_cancel_right]

theorem principal (n : ℕ) :
    unit ((n:ℤ)^6-1)=mix (rel n) ![(n:ℤ)^5,(n:ℤ)^4,(n:ℤ)^3,(n:ℤ)^2,n,1] := by
  funext i
  fin_cases i <;> norm_num [unit,mix,rot,rel,sum_apply,Fin.sum_univ_succ,Fin.sub_def] <;> ring

theorem rotation {n : ℕ} {Q : ℤ} (period : Q ∣ (n:ℤ)^6-1) (a : V) (j : Fin 6) :
    ev n (rot a j) ≡ ev n a*(n:ℤ)^j.val [ZMOD Q] := by
  unfold ev
  rw [sum_mul]
  have r : ∑ i : Fin 6,rot a j i*(n:ℤ)^i.val=
      ∑ i : Fin 6,a i*(n:ℤ)^(i+j).val := by
    symm;apply Fintype.sum_equiv (Equiv.addRight j)
    intro i;change _=a (i+j-j)*(n:ℤ)^(i+j).val;rw [add_sub_cancel_right]
  rw [r,Int.modEq_iff_dvd,←sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [mul_assoc,←pow_add,←mul_sub]
  apply dvd_mul_of_dvd_right
  have e : (i+j).val=(i.val+j.val)%6 := rfl
  rw [e]
  by_cases h : i.val+j.val<6
  · rw [Nat.mod_eq_of_lt h,sub_self];exact dvd_zero _
  have t : i.val+j.val=(i.val+j.val)%6+6 := by omega
  rw [show (n:ℤ)^(i.val+j.val)=(n:ℤ)^((i.val+j.val)%6)*(n:ℤ)^6 by rw [←pow_add,←t],
    ←mul_sub_one]
  exact dvd_mul_of_dvd_right period _

theorem multiply {n : ℕ} {Q : ℤ} (period : Q ∣ (n:ℤ)^6-1) (a w : V) :
    ev n (mix a w) ≡ ev n a*ev n w [ZMOD Q] := by
  have e : ev n (mix a w)=∑ j : Fin 6, w j*ev n (rot a j) := by
    simp [ev,mix,Fin.sum_univ_succ];ring
  rw [e,show ev n w=∑ j : Fin 6, w j*(n:ℤ)^j.val from rfl,mul_sum,
    Int.modEq_iff_dvd,←sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [mul_left_comm,←mul_sub]
  exact dvd_mul_of_dvd_right (rotation period a i).dvd _

theorem complement {n M C : ℕ} {a w : V} (eq : (M:ℤ)*C=(n:ℤ)^6-1)
    (ha : (M:ℤ) ∣ ev n a) (hw : (C:ℤ) ∣ ev n w) :
    ((n:ℤ)^6-1) ∣ ev n (mix a w) := by
  apply (multiply (n:=n) (dvd_refl _) a w).dvd_iff.mpr
  rw [←eq];exact mul_dvd_mul ha hw

end BitRace.Hex
