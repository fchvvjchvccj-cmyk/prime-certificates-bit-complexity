import LucasBraidSingle
/-! 用两支末式的和代替完整七倍。与六乘积差商共享前三个中间量。 -/
namespace LucasBraid
open LucasTwoGate LucasDeltaFast
variable {R : Type} [CommRing R] {x u y v : R}

def total (s t : R) :=
  let m := s*t
  let r := s^2+t^2-4
  m^3-m^2-3*m*r+2*r-2*m+2

theorem cheap (s t : R) :
    total s t =
    let m := s*t
    let z := (s-t)^2
    m^2*(m-7)-3*(z*m)+14*m+2*z-6 := by
  unfold total
  ring

theorem sumPair (a : x*u=1) (b : y*v=1) :
    total (x+u) (y+v)=P (x*y+u*v)+P (x*v+u*y) := by
  obtain ⟨s,t⟩ := pairSum a b
  unfold total
  dsimp only
  rw [←s,←t]
  unfold P;ring

variable {K : Type} [Field K] {p n k : ℕ}

theorem visible {x u y v : K} (a : x*u=1) (b : y*v=1)
    (q : six (x+u) (-(y+v))=0) (h : total (x+u) (y+v)≠0)
    (z : x*y+u*v=x*v+u*y) : False := by
  rw [branch a b,z,mul_self_eq_zero] at q
  rw [sumPair a b,z,q,add_zero] at h
  exact h rfl
theorem projectSum (pr : p.Prime) (dv : p ∣ n) (nt : p≠2) (ns : p≠7)
    (X Y : ZMod n) (ok : gate k X Y=0) :
    rank 1 k ∣ p*p-1 ∧
    (ZMod.castHom dv (ZMod p) (total (front k X) (front k Y)) ≠ 0 →
      rank 1 k ∣ p-1 ∨ rank 1 k ∣ p+1) := by
  let : Fact p.Prime := ⟨pr⟩
  let E := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) E).comp (ZMod.castHom dv (ZMod p))
  have two : (2:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=2),Ne,CharP.cast_eq_zero_iff E p]
    exact fun h => nt ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h)
  have seven : (7:E)≠0 := by
    rw [←Nat.cast_ofNat (R:=E) (n:=7),Ne,CharP.cast_eq_zero_iff E p]
    exact fun h => ns ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h)
  obtain ⟨x,u,a,hx⟩ := roots two (g X)
  obtain ⟨y,v,b,hy⟩ := roots two (g Y)
  have s : (x+u)^p=x+u := by rw [←hx];simp [g,←map_pow,ZMod.pow_card]
  have t : (y+v)^p=y+v := by rw [←hy];simp [g,←map_pow,ZMod.pow_card]
  have h := congrArg g ok
  unfold gate six front at h
  simp only [map_add,map_sub,map_zero,map_mul,map_pow,map_ofNat,map_neg,mapTimes,hx,hy] at h
  have r := (dual (k:=k) a b h).1
  have w (d : P (front k (x*y+u*v))=0) (e : P (front k (x*v+u*y))=0) :
      total (front k (x+u)) (front k (y+v))=0 := by
    have A : x^(8*7^k)*u^(8*7^k)=1 := by rw [←mul_pow,a,one_pow]
    have B : y^(8*7^k)*v^(8*7^k)=1 := by rw [←mul_pow,b,one_pow]
    have c : x*y*(u*v)=1 := by rw [mul_mul_mul_comm,a,b,one_mul]
    have l : x*v*(u*y)=1 := by rw [mul_mul_mul_comm,a,mul_comm v,b,one_mul]
    rw [bridge c,mul_pow,mul_pow] at d
    rw [bridge l,mul_pow,mul_pow] at e
    rw [bridge a,bridge b,sumPair A B,d,e,add_zero]
  have z : rank 1 k ∣ p*p-1 ∧ (total (front k (x+u)) (front k (y+v))≠0 →
      rank 1 k ∣ p-1 ∨ rank 1 k ∣ p+1) := by
    rcases mul_eq_zero.mp r with f|f
    · exact one two seven a b s t f (w f)
    exact one two seven a (by rw [mul_comm];exact b : v*y=1) s
      (by rw [add_comm];exact t) f (fun h => w h f)
  refine ⟨z.1,fun neq => z.2 ?_⟩
  have q : g (total (front k X) (front k Y))≠0 := fun a => neq ((algebraMap (ZMod p) E).injective
    (a.trans (map_zero _).symm))
  unfold total front at q
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,mapTimes,hx,hy] at q
  exact q

theorem strong (gt : 1<n) (div : width k ∣ n+1) (cut : Exclude n k)
    (X Y : ZMod n) (ok : gate k X Y=0) (vis : total (front k X) (front k Y)≠0) :
    n.Prime := by
  have cp : n.Coprime (width k) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).of_dvd_right div
  apply finish gt div cut _ vis
  intro p pr dv
  have no := (Nat.Prime.coprime_iff_not_dvd pr).mp (cp.of_dvd_left dv)
  exact projectSum pr dv
    (by intro e;apply no;rw [e];exact dvd_mul_of_dvd_left (by decide) _)
    (by intro e;apply no;rw [e];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
    X Y ok
end LucasBraid
