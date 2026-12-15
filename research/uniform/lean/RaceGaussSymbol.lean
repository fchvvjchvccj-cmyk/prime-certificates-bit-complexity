import RaceGaussRank

/-! 定向相邻迹、特征分离、整因子上的加法与固定表秩。 -/
namespace BitRace.Gauss
variable {K : Type} [Field K] {v a b x y z w : K}

theorem oriented (iv : v*w=1) (ix : x*y=1) (ia : a*b=1) (ne : a≠b)
    (p : x+y=a+b) (t : v*x+w*y=v*a+w*b) (e : ℕ) (h : x=v^e) : x=a := by
  have m : (x-a)*(x-b)=0 := by linear_combination x*p-ix+ia
  rcases mul_eq_zero.mp m with g|g
  · exact sub_eq_zero.mp g
  have s : y=a := by linear_combination p-g
  rw [s,sub_eq_zero.mp g] at t
  have r : (w-v)*(a-b)=0 := by linear_combination t
  have f := sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_right (sub_ne_zero.mpr ne))
  rw [f] at iv
  have q : x*x=1 := by rw [h,←mul_pow,iv,one_pow]
  have eq := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ix) (ix.trans q.symm)
  exact eq.symm.trans s

theorem transport {N M d t : ℕ} (p : v^(M*d)=x) (h : v^(t*d)=y)
    (u : N=M*d) : x^t=y^M ∧ v^N=x := by
  rw [u,←p,←h,←pow_mul,←pow_mul]
  constructor
  · ring_nf
  · rfl

theorem separate {m t : ℕ} (odd : Odd m) (leg : z^2=1) (cx : x^7=1) (cy : y^7=1)
    (h : (-x)^t=(z*y)^m) : z=(-1:K)^t ∧ x^t=y^m := by
  have p : z^7=z := by rw [show 7=2*3+1 by decide,pow_succ,pow_mul,leg,one_pow,one_mul]
  have r := congrArg (fun j : K => j^7) h
  rw [pow_right_comm,pow_right_comm (z*y),show (-x)^7= -(x^7) by ring,
    cx,mul_pow,p,cy,mul_one] at r
  obtain ⟨k,e⟩ := odd
  have u : z^m=z := by rw [e,pow_succ,pow_mul,leg,one_pow,one_mul]
  rw [u] at r
  refine ⟨r.symm,?_⟩
  rw [neg_eq_neg_one_mul x,mul_pow,mul_pow,u,←r] at h
  exact mul_left_cancel₀ (by simp) h

theorem plus {A X Y u v : ℤ} (h : 14 ∣ A) (a : X-1=A*u) (b : Y-1=A*v) :
    X*Y-1=A*(u+v+A*u*v) ∧ u+v+A*u*v ≡ u+v [ZMOD 14] := by
  constructor
  · linear_combination Y*a+(1+A*u)*b
  · symm;rw [Int.modEq_iff_dvd,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

theorem info {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (c : I → ZMod 7) (d : J → ZMod 2) (t : ZMod 7) (r : ZMod 2) :
    Fintype.card {z : (I → ZMod 7) × (J → ZMod 2) //
      (∀ i, z.1 i=c i*t) ∧ (∀ j, z.2 j=d j*r)}=1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨(fun i => c i*t,fun j => d j*r),fun _ => rfl,fun _ => rfl⟩,?_⟩
  intro z
  exact Subtype.ext (Prod.ext (funext z.property.1) (funext z.property.2))

end BitRace.Gauss
