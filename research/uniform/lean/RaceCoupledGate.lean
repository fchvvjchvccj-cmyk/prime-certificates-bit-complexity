import RaceCoupledOrder

/-! 用幂和齐次化，直接在原环计算。 -/
namespace BitRace.Coupled
open OrbitEnd.Joint.SumGate PlusTrace
variable {R : Type} [CommRing R]

def powerSum (a b : R) : ℕ → R
  | 0 => 2
  | 1 => a
  | j+2 => a*powerSum a b (j+1)-b^2*powerSum a b j

def form (Y D : R) := -Y^3+Y^2*D+2*Y*D^2-D^3

def gate (c e : R) (d : ℕ) :=
  let D := c^2-3*e^2
  form (powerSum (2*(c^2+3*e^2)) D d) (D^d)

theorem cayley (u : R) : (u^2+6*u+3)^2-3*(u^2+2*u+3)^2= -2*(u^2-3)^2 := by ring

theorem mapSum {S : Type} [CommRing S] (f : R →+* S) (a b : R) (d : ℕ) :
    f (powerSum a b d)=powerSum (f a) (f b) d := by
  induction d using Nat.twoStepInduction with
  | zero | one => simp [powerSum,map_ofNat]
  | more j h k => simp [powerSum,k,h]

theorem mapGate {S : Type} [CommRing S] (f : R →+* S) (c e : R) (d : ℕ) :
    f (gate c e d)=gate (f c) (f e) d := by simp [gate,form,mapSum,map_ofNat]

theorem explicit {a b x y : R} (sum : a=x+y) (prod : b^2=x*y) (d : ℕ) :
    powerSum a b d=x^d+y^d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [powerSum];ring
  | one => simp [powerSum,sum]
  | more j h k => rw [powerSum,k,h,sum,prod];ring

variable {K : Type} [Field K] {c e δ : K} {d : ℕ}

theorem cleared (sq : δ^2=3) (d : ℕ) :
    gate c e d = form (((c+δ*e)^2)^d+((c-δ*e)^2)^d) (((c+δ*e)*(c-δ*e))^d) := by
  have a : 2*(c^2+3*e^2)=(c+δ*e)^2+(c-δ*e)^2 := by linear_combination -2*e^2*sq
  have b : c^2-3*e^2=(c+δ*e)*(c-δ*e) := by linear_combination e^2*sq
  unfold gate
  dsimp
  rw [explicit a (by rw [b,mul_pow]),b]

theorem unit (two : (2:K)≠0) (three : (3:K)≠0) (hd : 0<d) (v : gate c e d=0)
    (prim : c≠0 ∨ e≠0) : c^2-3*e^2≠0 := by
  intro z
  have ec : e≠0 := by
    intro h
    rw [h] at z
    simp at z
    exact prim.elim (fun r => r z) (fun r => r h)
  have a : 2*(c^2+3*e^2)≠0 := by
    rw [sub_eq_zero.mp z,←two_mul]
    exact mul_ne_zero two (mul_ne_zero two (mul_ne_zero three (pow_ne_zero _ ec)))
  unfold gate at v
  dsimp at v
  rw [z,explicit (x:=2*(c^2+3*e^2)) (y:=0) (by ring) (by ring),
    zero_pow hd.ne',add_zero] at v
  simp [form,a] at v

theorem decideGate (two : (2:K)≠0) (seven : (7:K)≠0) (sq : δ^2=3)
    (den : c^2-3*e^2≠0) (s k : ℕ) :
    gate c e (2^s*7^k)=0 ↔ orderOf ((c+δ*e)/(c-δ*e))=2^(s+1)*7^(k+1) := by
  let a := c+δ*e
  let b := c-δ*e
  have ab : a*b≠0 := by
    rw [show a*b=c^2-3*e^2 by unfold a b;linear_combination -e^2*sq]
    exact den
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ab
  have inv : a/b*(b/a)=1 := by field_simp
  rw [cleared sq,←terminal two seven inv s k,pair_eq inv]
  let i := 2^s*7^k
  have equiv : form ((a^2)^i+(b^2)^i) ((a*b)^i) =
      ((a*b)^i)^3*cubic (-((a/b)^i+(b/a)^i)) := by
    rw [div_pow,div_pow,mul_pow,←pow_mul,←pow_mul,mul_comm 2 i,pow_mul,pow_mul]
    unfold form cubic
    field_simp
    ring
  change form ((a^2)^i+(b^2)^i) ((a*b)^i)=0 ↔ _
  rw [equiv,mul_eq_zero,or_iff_right (pow_ne_zero _ (pow_ne_zero _ ab))]

end BitRace.Coupled
