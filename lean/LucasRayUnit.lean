import LucasRayHeight

/-! 负侧三阶与六阶的齐次入口。零测一旦成功，原分母自动可逆。 -/
namespace LucasRay
variable {R : Type} [CommRing R] {n k : ℕ}

theorem homogeneous (u v : R) :
    (2*u-v)^2-3*(u^2-u*v+v^2)=(u+v)*(u-2*v) ∧
    (2*u-v)^2-(u^2-u*v+v^2)=3*u*(u-v) := by constructor <;> ring

theorem autoUnit [NeZero n] (three : ¬3 ∣ n) (d C : ZMod n) (pos : 0<k)
    (ok : let x := pair d 1 k
          (2*x.1-x.2)^2=C*N x) : IsUnit (d^2-d+1) := by
  let m := d^2-d+1
  by_contra bad
  have fail : ¬ m.val.Coprime n := by
    rw [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val];exact bad
  obtain ⟨p,hp,g⟩ := Nat.exists_prime_and_dvd (show m.val.gcd n≠1 from fail)
  have h := g.trans (Nat.gcd_dvd_right ..)
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let f := (algebraMap (ZMod p) K).comp (ZMod.castHom h (ZMod p))
  have zero : f (d^2-d+1)=0 := by
    change f m=0
    rw [←ZMod.natCast_zmod_val m,map_natCast,CharP.cast_eq_zero_iff K p]
    exact g.trans (Nat.gcd_dvd_left ..)
  have nz : (3:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=3),Ne,CharP.cast_eq_zero_iff K p]
    intro j
    have r := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp j
    exact three (r ▸ h)
  let x := pair d 1 k
  have z : f (N x)=0 := by
    unfold x
    rw [norms,mul_one,one_pow,map_pow,zero,zero_pow pos.ne']
  have e := congrArg f ok
  change f ((2*x.1-x.2)^2)=f (C*N x) at e
  rw [map_pow,map_mul f C,z,mul_zero] at e
  have line := sq_eq_zero_iff.mp e
  rw [map_sub,map_mul,map_ofNat] at line
  simp only [N,map_add,map_sub,map_mul,map_pow] at z
  have u : f x.1=0 := by
    apply sq_eq_zero_iff.mp
    apply (mul_eq_zero.mp (show 3*(f x.1)^2=0 by
      linear_combination z+(f x.1+f x.2)*line)).resolve_left nz
  have v : f x.2=0 := by linear_combination 2*u-line
  have r : pair (f d) (1:K) k=(0,0) := by
    rw [←map_one f,mapPair]
    exact Prod.ext u v
  exact one_ne_zero (nonzero nz r).2

theorem gateUnit [NeZero n] (three : ¬3 ∣ n) (d : ZMod n) (pos : 0<k)
    (ok : let x := pair d 1 k
          (x.1+x.2)*(x.1-2*x.2)=0 ∨ 3*x.1*(x.1-x.2)=0) :
    IsUnit (d^2-d+1) := by
  let x := pair d 1 k
  have t := homogeneous x.1 x.2
  rcases ok with l|r
  · apply autoUnit three d 3 pos
    exact sub_eq_zero.mp (t.1.trans l)
  apply autoUnit three d 1 pos
  dsimp only
  rw [one_mul]
  exact sub_eq_zero.mp (t.2.trans r)

theorem conjugateGates (w v u t : R) (prod : w*v=1) (sum : w+v= -1) :
    let A := u+t*w
    let B := u+t*v
    A^2-A*B+B^2=(u+t)*(u-2*t) ∧ A^2+A*B+B^2=3*u*(u-t) := by
  let A := u+t*w
  let B := u+t*v
  have e : A+B=2*u-t := by unfold A B;linear_combination t*sum
  have m : A*B=u^2-u*t+t^2 := by unfold A B;linear_combination u*t*sum+t^2*prod
  have s := homogeneous u t
  change A^2-A*B+B^2=_ ∧ A^2+A*B+B^2=_
  rw [←s.1,←s.2,←e,←m]
  constructor <;> ring

end LucasRay
