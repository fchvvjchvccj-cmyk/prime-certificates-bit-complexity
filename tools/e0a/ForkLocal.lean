import GaussRotate

/-! 局部两方向。错误侧只需一个素数幂块，不预设余因子互素。 -/
namespace BitRace.ForkGate
open BitRace.Hidden BitRace.TwinTrace

theorem peelPower {p e u a : ℕ} (hp : p.Prime)
    (dvd : e ∣ u*p^a) (miss : ¬e ∣ u) : p ∣ e := by
  by_contra no
  exact miss (((hp.coprime_iff_not_dvd.mpr no).symm.pow_right a).dvd_of_dvd_mul_right dvd)

variable {L : Type*} [Field L]

theorem fixed {x y : L} (unit : x*y=1) (t : ℕ) :
    D (x+y) (t+1)=x+y ↔ x^t=1 ∨ x^(t+2)=1 := by
  rw [traceD unit,← sub_eq_zero]
  have n : x^(t+1) ≠ 0 := pow_ne_zero _ (left_ne_zero_of_mul_eq_one unit)
  have p : x^(t+1)*y^(t+1)=1 := by rw [← mul_pow,unit,one_pow]
  have h : x^(t+1)*(x^(t+1)+y^(t+1)-(x+y))=(x^t-1)*(x^(t+2)-1) := by
    rw [pow_succ] at p
    rw [pow_succ,pow_succ x (t+1),pow_succ]
    linear_combination p-x^t*unit
  rw [← sub_eq_zero (a:=x^t),← sub_eq_zero (a:=x^(t+2)),← mul_eq_zero,← h,
    mul_eq_zero,or_iff_right n]

theorem branch {q p r u t a : ℕ} [Fact q.Prime] [CharP L q] [IsAlgClosed L]
    (rp : r.Prime) (pp : p.Prime) (dr : t+2=r) (dp : t=u*p^a)
    (v : L) (stable : v^q=v) (two : (2:L)≠0)
    (hit : D v (t+1)=v) (guard : D v u≠2) : Signed r q ∨ Signed p q := by
  obtain ⟨x,y,h,rfl⟩ := root v two
  have miss : ¬orderOf x ∣ u := by
    intro d
    have a1 := orderOf_dvd_iff_pow_eq_one.mp d
    have b1 : x^u*y^u=1 := by rw [←mul_pow,h,one_pow]
    rw [a1,one_mul] at b1
    apply guard
    rw [traceD h,a1,b1]
    ring
  have dir := sign h stable
  rcases (fixed h t).mp hit with a1|a1
  · have d := orderOf_dvd_of_pow_eq_one a1
    rw [dp] at d
    have z := peelPower pp d miss
    exact .inr (dir.imp (dvd_trans z) (dvd_trans z))
  · rw [dr] at a1
    rcases (Nat.dvd_prime rp).mp (orderOf_dvd_of_pow_eq_one a1) with z|z
    · exact (miss (by rw [z]; exact one_dvd _)).elim
    · rw [z] at dir
      exact .inl dir

theorem residue {n q p r u t a : ℕ} (hq : q.Prime) (qn : q ∣ n) (odd : ¬2 ∣ n)
    (rp : r.Prime) (pp : p.Prime) (dr : t+2=r) (dp : t=u*p^a)
    (x : ZMod n) (hit : D x (t+1)=x) (guard : ZMod.castHom qn (ZMod q) (D x u-2) ≠ 0) :
    Signed r q ∨ Signed p q := by
  have : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  let f := ZMod.castHom qn (ZMod q)
  let g := algebraMap (ZMod q) K
  have two : (2:K) ≠ 0 := by
    intro h
    have z : ((2:ℕ):K)=0 := by simpa using h
    have d := (CharP.cast_eq_zero_iff K q _).mp z
    exact odd (((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left hq.ne_one) ▸ qn)
  apply branch rp pp dr dp (g (f x)) (by rw [←map_pow,ZMod.pow_card]) two
  · have e := congrArg (g.comp f) hit
    rwa [(mapTrace _ _ _).1] at e
  · intro bad
    apply guard
    apply g.injective
    change g.comp f _ = _
    rw [map_sub,(mapTrace _ _ _).1,map_ofNat,map_zero]
    exact sub_eq_zero.mpr bad

end BitRace.ForkGate
