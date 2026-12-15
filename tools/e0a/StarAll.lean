import StarThree

/-! 单位保护对每个素因子分别选方向。允许保护指数含未分解块。 -/
namespace BitRace.Star
open BitRace.Hidden BitRace.Recover BitRace.TwinTrace BitRace.Tri

theorem every {n : ℕ} (odd : ¬2 ∣ n) (x : ZMod n) (j k w : ℕ)
    (large : j+2≤k) (hit : test x (D x (j+1)) (D x k)=0)
    (unit : IsUnit (D x w-2)) (q : ℕ) (hq : Nat.Prime q) (d : q ∣ n) :
    ∃ e, Signed e q ∧ Side j k e ∧ ¬ e ∣ w := by
  have guard : D (ZMod.castHom d (ZMod q) x) w ≠ 2 := by
    have : Fact q.Prime := ⟨hq⟩
    have z := (unit.map (ZMod.castHom d (ZMod q))).ne_zero
    rwa [map_sub,(mapTrace _ _ _).1,map_ofNat,sub_ne_zero] at z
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
  refine ⟨orderOf a,sign h stable,?_,?_⟩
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

theorem primary {q p u e w : ℕ} (hp : p.Prime)
    (side : Signed e q) (dv : e ∣ u*p) (uw : u ∣ w)
    (miss : ¬e ∣ w) : Signed p q := by
  have d := TwinTrace.peel hp dv (fun h => miss (dvd_trans h uw))
  exact side.imp (dvd_trans d) (dvd_trans d)

theorem opposite {h : ℕ} (hp : h.Prime) {a b : ℤ}
    (odd : (h:ℤ)%2=1) (five : (h:ℤ)%5=3)
    (ap : 2≤a) (bp : 2≤b) (ae : a%2=0) (be : b%2=0)
    (prod : (1+a*h)*(b*h-1)=(h:ℤ)^4+(h:ℤ)^2-1) : False := by
  have H : (0:ℤ)<h := by exact_mod_cast hp.pos
  let k : ℤ := (h:ℤ)^2+1-a*b
  have e : b-a=k*h := by
    apply mul_left_cancel₀ H.ne'
    unfold k
    linear_combination prod
  exact same hp odd five ap bp ae be e (by unfold k;ring)

theorem count {n M : ℕ} (pos : 1<n) (small : n<M^4)
    (lower : ∀ q, Nat.Prime q → q ∣ n → M≤q)
    (two : ∀ x y, Nat.Prime x → Nat.Prime y → n=x*y → False)
    (three : ∀ x y z, Nat.Prime x → Nat.Prime y → Nat.Prime z → n=x*y*z → False) :
    n.Prime := by
  have peel (x : ℕ) (h : 1<x) (np : ¬Nat.Prime x) :
      ∃ a b, Nat.Prime a ∧ 1<b ∧ x=a*b := by
    have p := Nat.minFac_prime (show x≠1 by omega)
    obtain ⟨b,hb⟩ := Nat.minFac_dvd x
    refine ⟨_,b,p,?_,hb⟩
    by_contra! no
    rcases show b=0 ∨ b=1 by omega with z|z
    · rw [z,mul_zero] at hb;omega
    · rw [z,mul_one] at hb
      exact np (hb.symm ▸ p)
  by_contra np
  obtain ⟨a,b,p,h,e⟩ := peel n pos np
  obtain ⟨c,d,u,v,g⟩ := peel b h (fun t => two a b p t e)
  have ac : n=a*c*d := by rw [e,g,mul_assoc]
  obtain ⟨i,j,r,s,t⟩ := peel d v (fun z => three a c d p u z ac)
  have hj : M≤j := le_trans (lower _ (Nat.minFac_prime (by omega : j≠1))
    ((Nat.minFac_dvd j).trans (by rw [ac,t];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)))
    (Nat.le_of_dvd (by omega) (Nat.minFac_dvd j))
  have ha := lower a p ⟨b,e⟩
  have hc := lower c u (by rw [ac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hi := lower i r (by rw [ac,t];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  apply (not_le.mpr small)
  rw [ac,t,show M^4=M*M*(M*M) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul ha hc) (Nat.mul_le_mul hi hj)

end BitRace.Star
