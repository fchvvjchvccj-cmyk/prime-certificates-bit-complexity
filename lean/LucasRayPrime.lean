import LucasRayJump

/-! 给整段跳步回归提供已证素数。素数证明本身不计作跳步算法。 -/
namespace LucasRayPrime
open BitRace.Hidden LucasBlend LucasDelta
variable {n k : ℕ}

def five {R : Type} [CommRing R] (x : R) := x*((x^2-5)*x^2+5)

theorem repeatFive {R : Type} [CommRing R] (x : R) (j : ℕ) :
    five^[j] x=D x (5^j) := by
  induction j with
  | zero => simp [D]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ,←compose]
    generalize D x (5^j)=t
    simp only [five,D]
    ring

theorem certify (big : 1<n) (odd : n%2=1) (small : n<(5^(k+1)-1)^2) (x : ZMod n)
    (hit : five^[k+1] x=2) (check : (five^[k] x-2).val.Coprime n) : n.Prime := by
  have pr := Nat.minFac_prime (by omega : n≠1)
  have dv := Nat.minFac_dvd n
  let p := n.minFac
  let : Fact p.Prime := ⟨pr⟩
  let : NeZero n := ⟨by omega⟩
  let E := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) E).comp (ZMod.castHom dv (ZMod p))
  have two : (2:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=2),Ne,CharP.cast_eq_zero_iff E p]
    intro h
    have f : p=2 := (Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h
    change p ∣ n at dv
    rw [f] at dv
    omega
  obtain ⟨z,u,a,s⟩ := LucasBraid.roots two (g x)
  have fr : (z+u)^p=z+u := by rw [←s];simp [g,←map_pow,ZMod.pow_card]
  have ff (d : ℕ) : g (five^[d] x)=2 ↔ orderOf z ∣ 5^d := by
    rw [repeatFive,mapD,s,LucasBlend.eval a,orderOf_dvd_iff_pow_eq_one]
    have b : z^(5^d)*u^(5^d)=1 := by rw [←mul_pow,a,one_pow]
    constructor
    · intro e
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linear_combination z^(5^d)*e-b
    intro e
    rw [e,one_mul] at b
    rw [e,b];ring
  have v := (ZMod.isUnit_iff_coprime _ n).mpr check
  rw [ZMod.natCast_zmod_val] at v
  have nz := (v.map g).ne_zero
  rw [map_sub,map_ofNat,sub_ne_zero] at nz
  obtain ⟨j,hj,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
    ((ff (k+1)).mp (by rw [hit,map_ofNat]))
  have t : j=k+1 := by
    by_contra he
    exact nz ((ff k).mpr (by rw [e];exact Nat.pow_dvd_pow 5 (by omega)))
  have dir := sign a fr
  rw [e,t] at dir
  have u1 : 5^(k+1)≤p+1 := by
    rcases dir with d|d
    · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) d).trans (by unfold p;omega)
    exact Nat.le_of_dvd (Nat.succ_pos _) d
  by_contra h
  exact (Nat.not_le.mpr small) ((Nat.pow_le_pow_left (by omega : 5^(k+1)-1≤p) 2).trans
    (Nat.minFac_sq_le_self (by omega) h))

def walk {R : Type} [CommRing R] (x : R) (t : ℕ) :=
  (fun y : R × R => (y.2, x*y.2-y.1))^[t] (2,x)

set_option exponentiation.threshold 512

def modulus := 6*241*5^410-1
def seed : ZMod modulus := (walk (4:ZMod modulus) 1446).1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
theorem example963 : Nat.Prime modulus := by
  apply certify (k:=409) (by decide) (by decide) (by decide) seed
  · decide +kernel
  · decide +kernel

end LucasRayPrime
