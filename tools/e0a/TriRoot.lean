import TriTrace

/-! 从统一保护迹取得同一个素因子及一个未被保护指数吃掉的方向。 -/
namespace BitRace.Tri
open BitRace.Hidden BitRace.Recover BitRace.TwinTrace BitRace.GaussGate

theorem pick {n : ℕ} (hn : 0<n) (x : ZMod n) (j k w : ℕ)
    (cp : ((k^2-(j+2)^2)*(k^2-j^2)).Coprime n) (large : j+2≤k)
    (hit : test x (D x (j+1)) (D x k)=0) (ne : (D x w-2)^2≠0) :
    ∃ q, Nat.Prime q ∧ ∃ dv : q ∣ n, D (ZMod.castHom dv (ZMod q) x) w ≠ 2 := by
  let : NeZero n := ⟨hn.ne'⟩
  have z := liftTest x j k w hit
  rw [twice] at z
  have ok (q : ℕ) (hq : q.Prime) (dv : q ∣ n) (a : ZMod n)
      (u : ZMod.castHom dv (ZMod q) a=ZMod.castHom dv (ZMod q) 2) :
      ZMod.castHom dv (ZMod q)
      ((slope a k-slope a (j+2))*(slope a k-slope a j)) ≠ 0 := by
    rw [map_ofNat] at u
    rw [map_mul,map_sub,map_sub,atTwo _ u,atTwo _ u,atTwo _ u]
    intro bad
    apply hq.not_dvd_one
    rw [←cp.gcd_eq_one]
    refine Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp ?_) dv
    rw [Nat.cast_mul,Nat.cast_sub (by gcongr),Nat.cast_sub (by gcongr;omega)]
    simpa only [Nat.cast_pow] using bad
  obtain ⟨q,hq,d,h⟩ := visible hn _ _ _ 2 ne z (fun q h d => ok q h d _)
  rw [(mapTrace _ _ _).1,map_ofNat] at h
  exact ⟨q,hq,d,h⟩

theorem split {K : Type*} [Field K] {x y : K} (h : x*y=1)
    {m k : ℕ} (le : m≤k) (eq : D (x+y) k=D (x+y) m) :
    orderOf x ∣ k+m ∨ orderOf x ∣ k-m := by
  rw [traceD h,traceD h] at eq
  have e : (x^k-x^m)*(x^(k+m)-1)=0 := by
    rw [pow_add]
    have a : x^k*y^k=1 := by rw [←mul_pow,h,one_pow]
    have b : x^m*y^m=1 := by rw [←mul_pow,h,one_pow]
    linear_combination x^k*x^m*eq-x^m*a+x^k*b
  rcases mul_eq_zero.mp e with d|d
  · right
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ (pow_ne_zero m (left_ne_zero_of_mul_eq_one h))
    rw [←pow_add,Nat.sub_add_cancel le,one_mul,sub_eq_zero.mp d]
  · exact .inl (orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp d))

def Side (j k e : ℕ) : Prop :=
  (e ∣ k+(j+2) ∨ e ∣ k-(j+2)) ∨ (e ∣ k+j ∨ e ∣ k-j)

theorem direction {n : ℕ} (pos : 0<n) (odd : ¬2 ∣ n) (x : ZMod n) (j k w : ℕ)
    (cp : ((k^2-(j+2)^2)*(k^2-j^2)).Coprime n) (large : j+2≤k)
    (hit : test x (D x (j+1)) (D x k)=0) (ne : (D x w-2)^2≠0) :
    ∃ q e, Nat.Prime q ∧ q ∣ n ∧ Signed e q ∧ Side j k e ∧ ¬ e ∣ w := by
  obtain ⟨q,hq,d,guard⟩ := pick pos x j k w cp large hit ne
  have : Fact q.Prime := ⟨hq⟩
  let L := AlgebraicClosure (ZMod q)
  let f := ZMod.castHom d (ZMod q)
  let g := algebraMap (ZMod q) L
  have two : (2:L)≠0 := by
    intro h
    have t : ((2:ℕ):L)=0 := by simpa using h
    have h2 := (CharP.cast_eq_zero_iff L q _).mp t
    exact odd (((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hq.ne_one) ▸ d)
  obtain ⟨a,b,h,ab⟩ := root (g (f x)) two
  have stable : (a+b)^q=a+b := by rw [ab,←map_pow,ZMod.pow_card]
  refine ⟨q,orderOf a,hq,d,sign h stable,?_,?_⟩
  · rw [triple] at hit
    have z := congrArg (g.comp f) hit
    simp only [map_mul,map_sub,(mapTrace (g.comp f) _ _).1,map_zero,
      RingHom.comp_apply,←ab] at z
    exact (mul_eq_zero.mp z).imp
      (fun z => split h large (sub_eq_zero.mp z))
      (fun z => split h (by omega : j≤k) (sub_eq_zero.mp z))
  · intro dw
    have u := orderOf_dvd_iff_pow_eq_one.mp dw
    have v : a^w*b^w=1 := by rw [←mul_pow,h,one_pow]
    rw [u,one_mul] at v
    apply guard
    apply g.injective
    change g (D (f x) w)=g 2
    rw [(mapTrace _ _ _).1,map_ofNat,←ab,traceD h,u,v]
    ring

end BitRace.Tri
