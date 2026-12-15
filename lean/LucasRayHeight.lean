import LucasRayScale

/-! 射影高度中唯一需要剥离的有理素数是三。 -/
namespace LucasRay
variable {a c : ℤ} {p k : ℕ}

theorem nonzero {K : Type} [Field K] [IsAlgClosed K] (three : (3:K)≠0)
    {x y : K} (h : pair x y k=(0,0)) : x=0 ∧ y=0 := by
  let : NeZero (3:K) := ⟨three⟩
  obtain ⟨w,r⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
  have m : w*w^2=1 := by rw [←pow_succ',r.pow_eq_one]
  have s : w+w^2= -1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (r.ne_one (by decide)))
    linear_combination m
  have l := coord w (show w^2+w+1=0 by linear_combination s) x y k
  have t := coord (w^2) (show (w^2)^2+w^2+1=0 by linear_combination (w^2)*s-m) x y k
  simp only [h,zero_mul,zero_add] at l t
  have u := eq_zero_of_pow_eq_zero l.symm
  have v := eq_zero_of_pow_eq_zero t.symm
  have z : w-w^2≠0 := by
    intro g
    apply three
    linear_combination (w+w^2-1)*s - (w-w^2)*g - 4*m
  have f : y*(w-w^2)=0 := by linear_combination u-v
  have b := (mul_eq_zero.mp f).resolve_right z
  exact ⟨by simpa [b] using u,b⟩

theorem common (pr : p.Prime)
    (x : (p:ℤ) ∣ (pair a c k).1) (y : (p:ℤ) ∣ (pair a c k).2)
    (prim : ¬ ((p:ℤ) ∣ a ∧ (p:ℤ) ∣ c)) : p=3 := by
  by_contra hp
  let : Fact p.Prime := ⟨pr⟩
  let K := AlgebraicClosure (ZMod p)
  let f := (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p))
  have nz : (3:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=3),Ne,CharP.cast_eq_zero_iff K p]
    exact fun t => hp ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp t)
  have eq (z : ℤ) : f z=0 ↔ (p:ℤ) ∣ z := by
    rw [RingHom.comp_apply,←map_zero (algebraMap (ZMod p) K),
      (algebraMap (ZMod p) K).injective.eq_iff,Int.coe_castRingHom]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd z p
  have h : pair (f a) (f c) k=(0,0) := by rw [mapPair,(eq _).mpr x,(eq _).mpr y]
  obtain ⟨u,v⟩ := nonzero nz h
  exact prim ⟨(eq _).mp u,(eq _).mp v⟩

theorem strip (h : 3 ∣ a^2-a*c+c^2) (prim : ¬ (3 ∣ a ∧ 3 ∣ c)) :
    ∃ u v : ℤ, a=u+v ∧ c=2*v-u ∧ a^2-a*c+c^2=3*(u^2-u*v+v^2) ∧ ¬3 ∣ u^2-u*v+v^2 := by
  have e : (a:ZMod 3)^2-a*c+(c:ZMod 3)^2=0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2-a*c+c^2) 3).mpr h
  have table : ∀ x y : ZMod 3, x^2-x*y+y^2=0 → x+y=0 := by decide +kernel
  have s : 3 ∣ a+c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast;exact table _ _ e)
  obtain ⟨v,hv⟩ := s
  have r : c=2*v-(a-v) := by omega
  have l : a^2-a*c+c^2=3*((a-v)^2-(a-v)*v+v^2) := by rw [r];ring
  refine ⟨a-v,v,by ring,r,l,fun t => prim (LucasRayJump.ramified a c ?_)⟩
  rw [l]
  exact mul_dvd_mul (dvd_refl (3:ℤ)) t

end LucasRay
