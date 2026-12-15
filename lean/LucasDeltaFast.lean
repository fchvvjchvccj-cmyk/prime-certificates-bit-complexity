import LucasDeltaLift

namespace LucasDeltaFast
open LucasDelta LucasDeltaLift BitRace.Hidden
variable {R : Type*} [CommRing R] {n s k t a b p : ℕ}

def six (x y : R) :=
  let u := (x+y)^2
  let v := x*y
  let h := u-v
  h*((h-7)*h+14)-7+u*v*(7-2*h+v)

theorem fast (x y : R) : Q x y 7=six x y := by
  simp only [Q,D,six]
  ring

theorem exactSeven (hp : p.Prime) (gt : 3<p) (dv : p ∣ n)
    (con : n ≡ 1 [MOD 3]) (shape : ∃ m, n+1=2^(s+3)*7^(t+1)*(2*m+1))
    (ab : b≤a) (od : Odd (a+b)) (U V : ZMod n) (norm : U^2-3*V^2= -2)
    (ok : let r := D (-2*U^2-2) (2^(s+2)*7^t)
          six (D r a) (-D r b)=0) :
    p ≡ 1 [MOD 6*(2^(s+3)*7^(t+1))] ∨ p ≡ n [MOD 6*(2^(s+3)*7^(t+1))] := by
  have v : gate s 3 t a b U=0 := by
    unfold gate
    dsimp only
    rw [show 2*3+1=(7:ℕ) by decide,fast];exact ok
  obtain ⟨e,he,de,z⟩ := localFactor hp gt dv con shape ab od U V norm
    (by rw [v,map_zero] : ZMod.castHom dv (ZMod p) (gate s 3 t a b U)=0)
  have eq := ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd e de).resolve_left (by omega)
  rwa [eq] at z

theorem weak {X Y : ZMod n} [NeZero n] (j : ℕ)
    (top : D X j=D Y j) (ne : X≠Y) :
    ∃ p : ℕ, p.Prime ∧ ∃ h : p ∣ n, ZMod.castHom h (ZMod p) (Q X Y j)=0 := by
  let d := Q X Y j
  have bad : ¬ IsUnit d := by
    intro h
    have r : (X-Y)*d=0*d := by rw [zero_mul];unfold d;rw [diff,top,sub_self]
    exact ne (sub_eq_zero.mp (h.mul_right_cancel r))
  have u : ¬ d.val.Coprime n := by
    rw [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val];exact bad
  obtain ⟨p,hp,g⟩ := Nat.exists_prime_and_dvd (show d.val.gcd n≠1 from u)
  have h := g.trans (Nat.gcd_dvd_right ..)
  refine ⟨p,hp,h,?_⟩
  change ZMod.castHom h (ZMod p) d=0
  conv_lhs => arg 2;rw [←ZMod.natCast_zmod_val d]
  rw [map_natCast,ZMod.natCast_eq_zero_iff]
  exact g.trans (Nat.gcd_dvd_left ..)
end LucasDeltaFast
