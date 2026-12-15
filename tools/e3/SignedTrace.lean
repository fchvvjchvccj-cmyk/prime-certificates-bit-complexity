import Mathlib

namespace BitRace.Signed
open Finset
variable {R S : Type} [CommRing R] [CommRing S] {x y : R} {h M P n T : ℕ}

def D (t : R) : ℕ → R
  | 0 => 2
  | 1 => t
  | k+2 => t * D t (k+1) - D t k

theorem traceMap (f : R →+* S) (t : R) (i : ℕ) : f (D t i) = D (f t) i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [D,map_ofNat]
  | one => rfl
  | more i a b => simp [D,a,b]

theorem pair (xy : x*y=1) (i : ℕ) : D (x+y) i=x^i+y^i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [D]; ring
  | one => simp [D]
  | more i a b =>
    rw [D,b,a,pow_succ x (i+1),pow_succ y (i+1),pow_succ,pow_succ]
    linear_combination (x^i+y^i)*xy

theorem halves (xy : x*y=1) (hit : D (x+y) h=0) :
    x^(2*h)= -1 ∧ x^(4*h)=1 := by
  rw [pair xy] at hit
  have a : x^(2*h)= -1 := by
    rw [mul_comm,pow_mul]
    have b : x^h*y^h=1 := by rw [← mul_pow,xy,one_pow]
    linear_combination x^h*hit-b
  refine ⟨a,?_⟩
  rw [show 4*h=2*h*2 by omega,pow_mul,a]; norm_num

theorem drop (xy : x*y=1) (shape : P ∣ M-1 ∨ P ∣ M+1) (pos : 0<M)
    (miss : D (x+y) M ≠ x+y) : x^P ≠ 1 := by
  intro hx
  have hy : y^P=1 := by
    have a : x^P*y^P=1 := by rw [← mul_pow,xy,one_pow]
    rwa [hx,one_mul] at a
  apply miss
  rw [pair xy]
  rcases shape with ⟨b,hb⟩ | ⟨b,hb⟩
  · rw [show M=P*b+1 by omega,pow_succ,pow_succ,pow_mul,pow_mul,hx,hy]; simp
  have a : x^M=y := by
    rw [← mul_one (x^M),← xy,← mul_assoc,← pow_succ,hb,pow_mul,hx,one_pow,one_mul]
  have b' : y^M=x := by
    rw [← mul_one (y^M),← xy,mul_comm x y,← mul_assoc,← pow_succ,hb,pow_mul,hy,one_pow,one_mul]
  rw [a,b',add_comm]

/-- 按 LucasIdeal.stable 对单位元特化。 -/
theorem stable (unit : IsUnit (M:R)) (top : x^M=1) : (x-1)^2 ∣ x-1 := by
  let g := ∑ i ∈ range M, x^i
  have vanish : g*(x-1)=0 := by unfold g; rw [geom_sum_mul,top,sub_self]
  have hd : x-1 ∣ (M:R)-g := by
    have e : (M:R)=∑ _i ∈ range M, (1:R) := by simp
    unfold g
    conv_rhs => lhs; rw [e]
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro i _
    simpa using (dvd_sub_comm.mpr (sub_dvd_pow_sub_pow x 1 i))
  have hh := mul_dvd_mul hd (dvd_refl (x-1))
  rw [← sq,sub_mul _ g,vanish,sub_zero] at hh
  exact unit.dvd_mul_left.mp hh

/-- 沿用 Sext.extract 的极大理想构造。 -/
theorem visible (hw : x^2 ∣ x) (nz : x ≠ 0) :
    ∃ I : Ideal R, I.IsMaximal ∧ x ∉ I := by
  obtain ⟨a,ha⟩ := hw
  have bad : ¬ IsUnit (1-x*a) := by
    intro h
    apply nz
    apply h.mul_left_cancel
    rw [mul_zero]
    linear_combination ha
  obtain ⟨I,hi,mem⟩ := exists_max_ideal_of_mem_nonunits bad
  refine ⟨I,hi,fun h => hi.ne_top ?_⟩
  apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
  simpa using I.add_mem mem (I.mul_mem_right a h)

abbrev Quad (n T : ℕ) := QuadraticAlgebra (ZMod n) (-1) (T:ZMod n)

theorem roots (n T : ℕ) : ∃ x y : Quad n T, x*y=1 ∧ x+y=T := by
  refine ⟨⟨0,1⟩,⟨T,-1⟩,?_,?_⟩
  · ext <;> simp
  · rw [← map_natCast (algebraMap (ZMod n) (Quad n T)) T]
    ext <;> simp

theorem compose (n T i j : ℕ) :
    D (D (T : ZMod n) i) j = D (T:ZMod n) (i*j) := by
  obtain ⟨x,y,xy,s⟩ := roots n T
  apply (QuadraticAlgebra.algebraMap_injective (a:=(-1:ZMod n)) (b:=(T:ZMod n)))
  rw [traceMap,traceMap,traceMap,map_natCast,← s,pair xy,
    pair (show x^i*y^i=1 by rw [← mul_pow,xy,one_pow]),pair xy,pow_mul,pow_mul]

end BitRace.Signed
