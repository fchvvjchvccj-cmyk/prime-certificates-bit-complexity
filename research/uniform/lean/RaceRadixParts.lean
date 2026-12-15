import RaceRadixStep
import CubicLocal
import CubicParts

/-! 把同一个局部根上的降阶条件交给 E0a 的分块整除定理。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Radix
open Twist BitRace.CubicGate.Actual.Parts
variable {F H C d n : ℕ} {K : Type} [Field K] {x y : K}

theorem detect (xy : x*y=1) (i : ℕ) :
    V (x+y) i=2 ↔ orderOf x ∣ i := by
  rw [orderOf_dvd_iff_pow_eq_one]
  have e : x^i*y^i=1 := by rw [←mul_pow,xy,one_pow]
  unfold V
  rw [Inline.pair_eq xy]
  change x^i+y^i=2 ↔ x^i=1
  constructor
  · intro f
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination x^i*f - e
  · intro f
    rw [f,one_mul] at e
    rw [f,e];ring

theorem anchor (split : H=F*C) (hd : d ∣ H)
    (lower : ∀ p : ℕ, p.Prime → p ∣ F → ¬ d ∣ H/p) : F ∣ d := by
  obtain ⟨k,hk⟩ := hd
  have co : F.Coprime k := by
    by_contra bad
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (show Nat.gcd F k≠1 from bad)
    apply lower p hp (dvd_trans dv (Nat.gcd_dvd_left ..))
    apply Nat.dvd_div_of_mul_dvd
    rw [hk,mul_comm p]
    exact Nat.mul_dvd_mul_left _ (dvd_trans dv (Nat.gcd_dvd_right ..))
  apply co.dvd_of_dvd_mul_left
  rw [mul_comm,←hk,split]
  exact dvd_mul_right ..

theorem groupedOrder (L : List Part) (pn : 0<H) (split : H=F*C) (fd : F ∣ d)
    (hd : d ∣ H) (take : mass L ∣ C) (ok : ∀ u ∈ L, Valid H d u) :
    F*gain L ≤ d := by
  have fp : 0<F := Nat.pos_of_mul_pos_right (split ▸ pn : 0<F*C)
  obtain ⟨k,hk⟩ := hd
  have kp : 0<k := Nat.pos_of_mul_pos_left (hk ▸ pn : 0<d*k)
  obtain ⟨a,rfl⟩ := fd
  have ap : 0<a := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (hk ▸ pn : 0<F*a*k))
  have eq : C=a*k := by
    apply Nat.eq_of_mul_eq_mul_left fp
    rw [← split,hk,mul_assoc]
  rw [eq] at take
  apply Nat.mul_le_mul_left
  refine le_trans (BitRace.CubicGate.Actual.Parts.lower L ?_) (Nat.le_of_dvd ap (divide L kp take))
  intro u h
  obtain ⟨pos,miss,b⟩ := ok u h
  refine ⟨pos,?_,b⟩
  intro dv
  apply miss
  apply Nat.dvd_div_of_mul_dvd
  rw [hk,mul_comm u.size]
  exact Nat.mul_dvd_mul_left _ dv

theorem localOrder (xy : x*y=1) (L : List Part) (pn : 0<H) (split : H=F*C)
    (take : mass L ∣ C) (top : V (x+y) H=2)
    (base : ∀ p : ℕ, p.Prime → p ∣ F → V (x+y) (H/p)≠2)
    (ok : ∀ u ∈ L, 0<u.size ∧ V (x+y) (H/u.size)≠2 ∧ Rough u) :
    F ∣ orderOf x ∧ F*gain L ≤ orderOf x := by
  have hd := (detect xy H).mp top
  have fd := anchor split hd (fun p hp dv h => base p hp dv ((detect xy _).mpr h))
  refine ⟨fd,groupedOrder L pn split fd hd take ?_⟩
  intro u hu
  obtain ⟨a,b,c⟩ := ok u hu
  exact ⟨a,fun h => b ((detect xy _).mpr h),c⟩

theorem nonsplit {p : ℕ} (ca : p-1 ∣ n-1)
    (hn : 1<n) (odd : H%2=1) (side : H ∣ n+1)
    (dh : d ∣ H) (big : 1<d) (sign : d ∣ p-1 ∨ d ∣ p+1) : d ∣ p+1 := by
  rcases sign with h|h
  · have l := h.trans ca
    have r := dh.trans side
    have k : d ∣ 2 := by
      have g := Nat.dvd_sub r l
      rwa [show n+1-(n-1)=2 by omega] at g
    have de := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp k).resolve_left (by omega)
    rw [de] at dh
    omega
  · exact h
end BitRace.OrbitEnd.Joint.SumGate.Radix
