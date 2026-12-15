import RaceThirteen
import CubicParts

/-! 从一条主幂关系和三个常数表达式得到同一局部实际阶。 -/
namespace BitRace.Thirteen
open BitRace.CubicGate.Actual.Parts
variable {R : Type*} [CommRing R] {x : R} {n m Q F C B L : ℕ}

def atPow (x : R) (n i : ℕ) := x^(n^i)

theorem half (hq : Q=2*(m*(1+n+n^2+n^3+n^4+n^5)))
    (core : (x^2-4)^m=x) (g : pol x=0)
    (u : x^n=a x) (v : (a x)^n=b x) (w : (b x)^n=c x)
    (r : (c x)^n=d x) (s : (d x)^n=e x) :
    (x^2-4)^(Q/2)= -1 ∧ (x^2-4)^Q=1 := by
  have p : (x^2-4)^(Q/2)= -1 := by
    rw [hq,Nat.mul_div_cancel_left _ (by decide : 0<2),pow_mul,core]
    have t2 : x^(n^2)=b x := by rw [sq,pow_mul,u,v]
    have t3 : x^(n^3)=c x := by rw [pow_succ,pow_mul,t2,w]
    have t4 : x^(n^4)=d x := by rw [pow_succ,pow_mul,t3,r]
    have t5 : x^(n^5)=e x := by rw [pow_succ,pow_mul,t4,s]
    rw [pow_add,pow_add,pow_add,pow_add,pow_add,pow_one,u,t2,t3,t4,t5,normT g]
  refine ⟨p,?_⟩
  have z : Q=Q/2*2 := by omega
  conv_lhs => rw [z,pow_mul,p]
  ring

theorem miss {y A B : R} {l r k : ℕ}
    (ha : y^l=A) (hb : y^r=B) (neq : A^k≠B^k)
    (ex : Q/C+r*k=l*k) : ¬orderOf y ∣ Q/C := by
  intro h
  apply neq
  rw [←ha,←hb,←pow_mul,←pow_mul,←ex,pow_add,orderOf_dvd_iff_pow_eq_one.mp h,one_mul]

theorem forceTwo {s t d : ℕ} (split : Q=2^s*(2*t+1))
    (dv : d ∣ Q) (drop : ¬ d ∣ Q/2) : 2^s ∣ d := by
  obtain ⟨k,hk⟩ := dv
  have co : Nat.Coprime 2 k := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro u
    apply drop
    rw [hk]
    exact Nat.dvd_div_of_mul_dvd (by rw [mul_comm];exact Nat.mul_dvd_mul_left _ u)
  apply (co.pow_left s).dvd_of_dvd_mul_right
  rw [←hk,split]
  exact dvd_mul_right _ _

theorem extra {k : ℕ} (pos : 0<Q) (split : Q=orderOf x*k)
    (dvd : C ∣ Q) (drop : ¬orderOf x ∣ Q/C) :
    1<rem C k ∧ rem C k ∣ C := by
  have di : rem C k ∣ C := ⟨_,(restore C k).symm.trans (mul_comm _ _)⟩
  have po := Nat.pos_of_dvd_of_pos (di.trans dvd) pos
  refine ⟨?_,di⟩
  by_contra! le
  have g := restore C k
  rw [show rem C k=1 by omega,mul_one] at g
  apply drop
  have u : C ∣ k := g ▸ Nat.gcd_dvd_right C k
  exact Nat.dvd_div_of_mul_dvd (by rw [split,mul_comm];exact Nat.mul_dvd_mul_left _ u)

set_option maxHeartbeats 900000 in
theorem packet {q j : ℕ} (pos : 0<Q) (top : x^Q=1)
    (known : F ∣ orderOf x) (massD : F*(C*B*L) ∣ Q)
    (u : ¬orderOf x ∣ Q/C) (v : ¬orderOf x ∣ Q/B) (w : ¬orderOf x ∣ Q/L)
    (fr : x^q=x^(n^j)) :
    ∃ i t z : ℕ, (1 < i ∧ i ∣ C) ∧ (1 < t ∧ t ∣ B) ∧ (1 < z ∧ z ∣ L) ∧
      F*(i*t*z) ∣ orderOf x ∧ q ≡ n^j [MOD F*(i*t*z)] := by
  obtain ⟨k,hk⟩ := orderOf_dvd_of_pow_eq_one top
  have full := (dvd_mul_left (C*B*L) F).trans massD
  have mid := (dvd_mul_right (C*B) L).trans full
  refine ⟨_,_,_,extra pos hk ((dvd_mul_right C B).trans mid) u,
      extra pos hk ((dvd_mul_left B C).trans mid) v,extra pos hk ((dvd_mul_left L _).trans full) w,?_⟩
  have pk := Nat.pos_of_mul_pos_left (hk ▸ pos : 0<orderOf x*k)
  have pd : F*(rem C k*rem B k*rem L k) ∣ orderOf x := by
    obtain ⟨a,ha⟩ := known
    have hp : 0<F := Nat.pos_of_mul_pos_right (show 0<F*a by rw [←ha];exact Nat.pos_of_dvd_of_pos ⟨k,hk⟩ pos)
    rw [ha] at hk ⊢
    rw [hk,mul_assoc F a k] at massD
    have dd := Nat.dvd_of_mul_dvd_mul_left hp massD
    apply Nat.mul_dvd_mul_left
    apply dvd_trans (mul_dvd_mul (submul C B pk) (dvd_refl (rem L k)))
    apply dvd_trans (submul (C*B) L pk)
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_right (C*B*L) pk)
    rw [restore,Nat.dvd_gcd_mul_iff_dvd_mul,mul_comm k]
    exact dd
  have unit : IsUnit x := by
    refine .of_mul_eq_one (x^(Q-1)) ?_
    rw [←pow_succ',Nat.sub_add_cancel pos,top]
  have cmp (i j : ℕ) (le : i≤j) (eq : x^i=x^j) : i ≡ j [MOD orderOf x] := by
    apply (Nat.modEq_iff_dvd' le).mpr
    apply orderOf_dvd_of_pow_eq_one
    apply (unit.pow i).mul_right_inj.mp
    rw [←pow_add,Nat.add_sub_of_le le,mul_one,eq]
  refine ⟨pd,Nat.ModEq.of_dvd pd ?_⟩
  rcases le_total q (n^j) with h|h
  · exact cmp _ _ h fr
  · exact (cmp _ _ h fr.symm).symm
end BitRace.Thirteen
