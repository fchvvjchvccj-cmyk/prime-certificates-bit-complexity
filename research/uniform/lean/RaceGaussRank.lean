import RaceGaussFinish
import RaceCoupledDepth

/-! 固定起点的共轭碰撞与例外素数计数。高度和赋值须由选定常数另证。 -/
namespace BitRace.Gauss
open Finset Polynomial
variable {K : Type} [Field K]

theorem independent {a b c x y z : ℤ} (det : a^3+b^3+c^3-3*a*b*c≠0)
    (u : a*x+b*y+c*z=0) (v : c*x+a*y+b*z=0) (w : b*x+c*y+a*z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  refine ⟨?_,?_,?_⟩ <;> apply (mul_eq_zero.mp _).resolve_left det
  · linear_combination (a^2-b*c)*u+(c^2-a*b)*v+(b^2-a*c)*w
  · linear_combination (b^2-a*c)*u+(a^2-b*c)*v+(c^2-a*b)*w
  · linear_combination (c^2-a*b)*u+(b^2-a*c)*v+(a^2-b*c)*w

abbrev Box (h : ℕ) := Fin h × Fin h × Fin h
def point (a b c : K) {h : ℕ} (x : Box h) := a^x.1.val*b^x.2.1.val*c^x.2.2.val

theorem collide {a b c : K} {e h : ℕ} (pos : 0<e) (sm : e<h^3)
    (u : a^e=1) (v : b^e=1) (w : c^e=1) :
    ∃ x y : Box h, x≠y ∧ point a b c x=point a b c y := by
  classical
  let S := (univ : Finset (Box h)).image (point a b c)
  have l : S.card≤e := by
      have nz : (X^e-1 : Polynomial K)≠0 := by
        intro f
        have r := congrArg (eval (0:K)) f
        simp [zero_pow pos.ne'] at r
      apply (Coupled.zeros _ nz ?_).trans
      · exact (natDegree_sub_le ..).trans (by simp)
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        simp only [eval_sub,eval_pow,eval_X,eval_one,point,mul_pow]
        rw [pow_right_comm a,pow_right_comm b,pow_right_comm c,u,v,w];simp
  by_contra! no
  have inj : Function.Injective (point (h:=h) a b c) :=
    fun x y eq => by_contra fun ne => no x y ne eq
  unfold S at l
  rw [card_image_of_injective _ inj,card_univ] at l
  simp only [Box,Fintype.card_prod,Fintype.card_fin] at l
  exact sm.not_ge (by convert l using 1;ring)

theorem exceptions {primes tags : Finset ℕ} {b H : ℕ} (cost : ℕ → ℕ)
    (hp : ∀ p ∈ primes, p.Prime ∧ 2^b≤p)
    (ht : ∀ t ∈ tags, 0<cost t ∧ cost t≤2^H)
    (hit : ∀ p ∈ primes, ∃ t ∈ tags, p ∣ cost t) :
    b*primes.card≤H*tags.card := by
  classical
  have pair : (primes : Set ℕ).Pairwise (Function.onFun IsCoprime (fun p : ℕ => (p:ℤ))) := by
    intro i hi j hj ne
    change IsCoprime (i:ℤ) (j:ℤ)
    simpa [Int.isCoprime_iff_nat_coprime] using
      ((Nat.coprime_primes (hp i hi).1 (hp j hj).1).mpr ne)
  have dv : (∏ p ∈ primes, p) ∣ ∏ t ∈ tags, cost t := by
    rw [←Int.ofNat_dvd, Nat.cast_prod]
    apply prod_dvd_of_coprime pair
    intro i hi
    obtain ⟨t,h,d⟩ := hit i hi
    exact Int.ofNat_dvd.mpr (d.trans (dvd_prod_of_mem cost h))
  have pay := Nat.le_of_dvd (prod_pos fun i hi => (ht i hi).1) dv
  have lo := prod_le_prod (s:=primes) (f:=fun _ => 2^b) (g:=id) (fun i hi => (hp i hi).2)
  have up := prod_le_prod (s:=tags) (f:=cost) (g:=fun _ => 2^H) (fun i hi => (ht i hi).2)
  rw [prod_const,←pow_mul] at lo up
  exact (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp (lo.trans (pay.trans up))

theorem depth {b c g v G V : ℕ} (hb : 2000≤b) (hc : 100*c≤b)
    (gen : Fin g × Fin (2*b-c) ↪ Fin G) (ver : Fin v × Fin (2*b-c) ↪ Fin V)
    (hg : G≤CM.U b) (hv : V<CM.V b) :
    14*2^(g+v)<(2^(b*23/100))^3 := by
  have a := Coupled.layers (by omega : 2*c≤b) (by omega) (Coupled.paid gen ver hg hv)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 14<2^4) (by positivity))
  rw [←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end BitRace.Gauss
