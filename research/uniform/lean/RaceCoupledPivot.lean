import RaceCoupledFactors
import LucasPivot

/-! 末层本来就有分母的 d 次幂。直接借用它选共同素因子。 -/
namespace BitRace.Coupled
open OrbitEnd.Joint OrbitEnd.Joint.SumGate
variable {s k n p : ℕ}

theorem projective (two : 2≤n) (odd : n%2=1) (a : 3 ∣ n-1) (h : level s k ∣ n+1)
    (c e : ZMod n) (v : gate c e (last s k)=0)
    (big : n.size ≤ last s k) (guard : (c^2-3*e^2)^(last s k)≠0) : Aligned n 3 (level s k) := by
  let : NeZero n := ⟨by omega⟩
  let D := c^2-3*e^2
  have bound (p : ℕ) (hp : p.Prime) (_ : p ∣ n) : n.factorization p ≤ last s k := by
    have pow := (hp.pow_dvd_iff_le_factorization (n:=n) (by omega)).mpr (le_refl (n.factorization p))
    exact (Nat.lt_size.mpr ((Nat.pow_le_pow_left hp.two_le _).trans
      (Nat.le_of_dvd (by omega) pow))).le.trans big
  have ne : ¬n ∣ D.val^(last s k) := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_pow,ZMod.natCast_zmod_val]
    exact guard
  obtain ⟨p,hp,d,pick⟩ := (LucasPivot.radical two bound D.val).mp ne
  have gt : 3<p := by
    have := hp.two_le
    by_contra! l
    interval_cases p <;> omega
  have not7 : p≠7 := by
    have := (dvd_mul_of_dvd_right (dvd_pow_self 7 (Nat.succ_ne_zero k)) (2^(s+2))).trans h
    intro z;rw [z] at d;omega
  refine ⟨by decide,a,p,hp,d,factors hp gt not7 d c e v ?_⟩
  by_contra! z
  apply pick
  rw [←ZMod.natCast_eq_zero_iff,←map_natCast (ZMod.castHom d (ZMod p)),ZMod.natCast_zmod_val]
  unfold D
  rw [map_sub,map_mul,map_pow,map_pow,z.1,z.2];ring

theorem capture (two : 2≤n) (base : Aligned n 3 (level s k)) (h : level s k ∣ n+1)
    (bad : ¬n.Prime) : ∃ u, 0<u ∧ 3*level s k*u<n ∧ 1+3*level s k*u ∣ n ∧ 1+3*level s k*u<n :=
  Quartic.shape two base h (((by decide : Nat.Coprime 3 2).pow_right _).mul_right
    ((by decide : Nat.Coprime 3 7).pow_right _)) bad

theorem carry {A B C L K U W T M : ℤ} {masks : List Radix.Mask}
    (two : 2≤n) (base : Aligned n 3 (level s k)) (h : level s k ∣ n+1)
    (eq : M=3*(level s k:ℤ)) (cut : Radix.Cuts M A B C L K U W T)
    (formN : 3*(n:ℤ)=A*M^3+C*M^2+B*M-3) (nc : ∀ y : ℤ, y^2*(y-B)-3*C*y≠9*A)
    (ok : ∀ q ∈ masks, Radix.valid q)
    (sift : Radix.cover masks M A B C L (L+K-1).toNat=true) : n.Prime := by
  by_contra bad
  obtain ⟨u,hu,_,dv,_⟩ := capture two base h bad
  apply Radix.exclude (u:=u) cut formN nc ok sift (by omega)
  rw [eq];exact_mod_cast dv

theorem large (two : 2≤n) (base : Aligned n 3 (level s k)) (h : level s k ∣ n+1)
    (small : n < (3*level s k+1)*(level s k-1)) : n.Prime := by
  by_contra bad
  obtain ⟨x,y,eq,hx,hy,xf,xh,_,yh⟩ := OrbitEnd.Joint.factors two base h bad
  have cp : Nat.Coprime 3 (level s k) := ((by decide : Nat.Coprime 3 2).pow_right _).mul_right
    ((by decide : Nat.Coprime 3 7).pow_right _)
  have xl := Nat.le_of_dvd (by omega : 0<x-1) (cp.mul_dvd_of_dvd_of_dvd xf xh)
  have yl := Nat.le_of_dvd (by omega : 0<y+1) yh
  rw [eq] at small
  exact small.not_ge (Nat.mul_le_mul (by omega) (by omega))
end BitRace.Coupled
