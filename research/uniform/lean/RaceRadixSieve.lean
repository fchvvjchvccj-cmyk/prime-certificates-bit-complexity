import RaceRadixCarry

/-! 位表只能标记非平方剩余。覆盖的每一位由内核重新计算。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Radix
open Twist Quartic

abbrev Mask := ℕ × ℕ
def valid (q : Mask) := 0<q.1 ∧ ∀ x : Fin q.1, q.2.testBit ((x.val*x.val)%q.1)=false

instance (q : Mask) : Decidable (valid q) := by unfold valid;infer_instance

def hit (s : List Mask) (d : ℕ) := s.any fun q => q.2.testBit (d%q.1)

theorem missed {s : List Mask} (ok : ∀ q ∈ s, valid q) (x : ℤ)
    (h : hit s (x^2).natAbs=true) : False := by
  obtain ⟨q,hq,e⟩ := List.any_eq_true.mp h
  obtain ⟨pos,v⟩ := ok q hq
  have bad := v ⟨x.natAbs%q.1,Nat.mod_lt _ pos⟩
  change q.2.testBit ((x^2).natAbs%q.1)=true at e
  rw [sq,Int.natAbs_mul,Nat.mul_mod] at e
  exact Bool.false_ne_true (bad.symm.trans e)

def cover (s : List Mask) (M A B C L : ℤ) (count : ℕ) :=
  (List.range count).all fun i => hit s (delta M A B C (i-L+1)).natAbs

theorem exclude {M A B C L K U W T N u : ℤ} {s : List Mask}
    (cut : Cuts M A B C L K U W T)
    (form : 3*N=A*M^3+C*M^2+B*M-3) (nc : ∀ y : ℤ, y^2*(y-B)-3*C*y≠9*A)
    (ok : ∀ q ∈ s, valid q) (sift : cover s M A B C L (L+K-1).toNat=true)
    (pos : 1≤u) (div : 1+M*u ∣ N) : False := by
  have co : IsCoprime (1+M*u) M := ⟨1,-u,by ring⟩
  have d : 1+M*u ∣ A*M^2+C*M+B+3*u := by
    apply co.dvd_of_dvd_mul_left
    rw [show M*(A*M^2+C*M+B+3*u)=3*N+(1+M*u)*3 by linear_combination -form]
    exact dvd_add (dvd_mul_of_dvd_right div _) (dvd_mul_right ..)
  obtain ⟨w,hw⟩ := d
  have wp : 1≤w := by
    have a := cut.ap
    have b := cut.bp
    have mp := cut.mp
    have c := cut.cp
    by_contra! f
    nlinarith only [hw,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤1+M*u)
      (by omega : w≤0),show 0≤A*M^2 by positivity,show 0≤C*M by positivity,b,pos]
  obtain ⟨t,x,l,r,e⟩ := middle cut nc pos wp hw.symm
  have k := List.all_eq_true.mp sift (t+L-1).toNat (List.mem_range.mpr (by omega))
  apply missed ok x
  rw [e]
  change hit s (delta M A B C ((↑(t+L-1).toNat : ℤ)-L+1)).natAbs=true at k
  rwa [show (↑(t+L-1).toNat : ℤ)-L+1=t by omega] at k

theorem prime {n j r : ℕ} {A B C L K U W T : ℤ} {s : List Mask}
    (two : 2≤n) (odd : n%2=1) (f : 3 ∣ n-1) (h : 7^(j+1) ∣ n+1)
    (z : ZMod n) (v : Twist.check z j=0)
    (cut : Cuts (6*7^(j+1)) A B C L K U W T)
    (form : 3*(n:ℤ)=A*(6*7^(j+1))^3+C*(6*7^(j+1))^2+B*(6*7^(j+1))-3)
    (nc : ∀ y : ZMod r, y^2*(y-B)-3*C*y≠9*A)
    (ok : ∀ q ∈ s, valid q)
    (sift : cover s (6*7^(j+1)) A B C L (L+K-1).toNat=true) : n.Prime := by
  by_contra bad
  obtain ⟨u,hu,_,dv,_⟩ := shape two (lift two odd f h z v) h
    ((by decide : Nat.Coprime 6 7).pow_right _) bad
  apply exclude (u:=u) cut form _ ok sift (by omega) (by exact_mod_cast dv)
  intro y e
  exact nc y (by exact_mod_cast congrArg (fun b : ℤ => (b:ZMod r)) e)

end BitRace.OrbitEnd.Joint.SumGate.Radix
