import tools.e3.ProbeOrder
namespace BitRace.Joint
open Signed Probe
variable {q r j k h T o : ℕ}

/-- 先切到指定的素因子，允许每个标签分别使用自己的二次代数。 -/
theorem localOrder (pr : q.Prime) (odd : Odd q) (ro : Odd r) (co : r.Coprime q)
    (four : 2^j ∣ 4*(h*r)) (hit : D (T:ZMod q) (h*r)=0)
    (nz : D (T:ZMod q) h ≠ 0) :
    ∃ o : ℕ, o ∣ 4*(h*r) ∧ 2^j ∣ o ∧ ¬ o ∣ 4*h ∧ (o ∣ q-1 ∨ o ∣ q+1) := by
  let : Fact q.Prime := ⟨pr⟩
  obtain ⟨x,y,xy,s⟩ := roots q T
  have H := liftHit s hit
  have ne : x^(4*h) ≠ 1 := by
    intro z
    obtain ⟨a,ha⟩ := ro
    have neg := (halves xy H).1
    rw [show 2*(h*r)=4*h*a+2*h by rw [ha]; ring,pow_add,pow_mul,z,one_pow,one_mul] at neg
    apply nz
    apply (QuadraticAlgebra.algebraMap_injective (a:=(-1:ZMod q)) (b:=(T:ZMod q)))
    rw [traceMap,map_natCast,← s,pair xy,map_zero]
    have e : x^h*y^h=1 := by rw [← mul_pow,xy,one_pow]
    rw [mul_comm,pow_mul,sq] at neg
    linear_combination y^h*neg-x^h*e
  have unit : IsUnit (r:Quad q T) := by
    rw [← map_natCast (algebraMap (ZMod q) (Quad q T))]
    exact ((ZMod.isUnit_iff_coprime r q).mpr co).map _
  have top : (x^(4*h))^r=1 := by rw [← pow_mul,mul_assoc]; exact (halves xy H).2
  obtain ⟨l,p,d,a,b,c,f,m⟩ :=
    component pr.one_lt odd xy s H (stable unit top) (sub_ne_zero.mpr ne)
  have eq := (Nat.prime_dvd_prime_iff_eq p pr).mp d
  subst l
  exact ⟨a,b,full four b c,m _ rfl,f⟩

theorem block (top : o ∣ k) (dv : r ∣ k) (miss : ¬ o ∣ k/r) :
    1 < Nat.gcd r o := by
  by_contra! bad
  have pos := Nat.pos_of_dvd_of_pos dv (show 0<k by
    by_contra! z
    rw [show k=0 by omega,Nat.zero_div] at miss
    exact miss (dvd_zero _))
  have a := Nat.gcd_pos_of_pos_left o pos
  have co : r.Coprime o := Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  exact miss ((Nat.dvd_div_iff_mul_dvd dv).mpr (co.mul_dvd_of_dvd_of_dvd dv top))

theorem align (big : 1≤q) (four : 4 ∣ 2^j)
    (p : 2^j ∣ o) (d : o ∣ q-1 ∨ o ∣ q+1) :
    o ∣ if 4 ∣ q-1 then q-1 else q+1 := by
  rcases d with h|h
  · rwa [ite_eq_left (four.trans (p.trans h))]
  have a := four.trans (p.trans h)
  rwa [ite_eq_right (show ¬4 ∣ q-1 by omega)]

end BitRace.Joint
