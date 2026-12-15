import LucasTwoGate
import LucasSparsePower
/-! 单迹验证。无需负二范数，允许 n+1 的二部大于所验阶的二部。 -/
namespace LucasSparseTrace
open LucasTwoGate BitRace.Hidden LucasSparseEnd
variable {n p j l h k : ℕ}

def test (k : ℕ) (X : ZMod n) := P (timesD (timesD X 2 2) 7 k)

theorem localOrder (pr : p.Prime) (dv : p ∣ n) (nt : p≠2) (ns : p≠7)
    (X : ZMod n) (eq : test k X=0) :
    8*7^(k+1) ∣ p-1 ∨ 8*7^(k+1) ∣ p+1 := by
  let : Fact p.Prime := ⟨pr⟩
  let E := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) E).comp (ZMod.castHom dv (ZMod p))
  have two : (2:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=2),Ne,CharP.cast_eq_zero_iff E p]
    exact fun h => nt ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h)
  have seven : (7:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=7),Ne,CharP.cast_eq_zero_iff E p]
    exact fun h => ns ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h)
  let T := g X
  obtain ⟨d,r⟩ := IsAlgClosed.exists_pow_nat_eq (T^2-4) (by decide : 0<2)
  let z := (T+d)/2
  let v := (T-d)/2
  have add : z+v=T := by unfold z v;field_simp;ring
  have unit : z*v=1 := by unfold z v;field_simp;linear_combination -r
  have stable : (z+v)^p=z+v := by rw [add];simp [T,g,←map_pow,ZMod.pow_card]
  have a := congrArg g eq
  unfold test P at a
  simp only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero,mapTimes] at a
  have ord := (exactGate two seven unit 0 k).mp (by rw [add];exact a)
  have q := sign unit stable
  rw [ord] at q
  exact q

theorem sound (bnd : Bound j l h) (rel : j+l=k+1) (gt : 1<n)
    (shape : n+1=(8*7^(k+1))*(3*(2*7^j)^2*(8*7^(k+1))+197*(2*7^j)))
    (X : ZMod n) (eq : test k X=0) : n.Prime := by
  obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  have d : 8*7^(k+1) ∣ n+1 := ⟨_,shape⟩
  have cp : n.Coprime (8*7^(k+1)) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_right d
  have no := (Nat.Prime.coprime_iff_not_dvd pr).mp (cp.of_dvd_left dv)
  have nt : q≠2 := by intro e;apply no;rw [e];exact dvd_mul_of_dvd_left (by decide) _
  have ns : q≠7 := by intro e;apply no;rw [e];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  apply LucasSparseEnd.prime bnd rfl _ gt shape pr dv (localOrder pr dv nt ns X eq)
  rw [←rel,pow_add];ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem sample : Nat.Prime 17310213343266618525358315567 := by
  apply sound (k:=8) LucasSparsePower.three (by decide) (by decide) (by decide)
    11121413531588438155601928295
  decide +kernel
end LucasSparseTrace
