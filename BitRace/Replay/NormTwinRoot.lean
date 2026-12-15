import BitRace.Replay.NormTwin

/-! 两个平方根可无损压为一个四次同余。分母为单位由输入互素性自动保证。 -/
namespace BitRace.NormOrbit.Twin

variable {n b : ℕ}

theorem recover {a : ℕ} (cop : (a*b).Coprime n) (eq : n ∣ form a b) :
    IsSquare (-7:ZMod n) ∧ IsSquare (-19:ZMod n) := by
  have unit := (ZMod.isUnit_iff_coprime _ _).mpr cop
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr eq
  obtain ⟨l,r⟩ := identities a b
  have u := congrArg (Int.cast : ℤ → ZMod n) l
  have v := congrArg (Int.cast : ℤ → ZMod n) r
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,z] at u v
  constructor
  · refine ⟨(left a b:ZMod n)*↑unit.unit⁻¹,?_⟩
    rw [←sq,mul_pow,eq_neg_of_add_eq_zero_left u,neg_mul_eq_neg_mul,
      mul_assoc,←mul_pow,unit.mul_val_inv]
    ring
  · refine ⟨(right a b:ZMod n)*↑unit.unit⁻¹,?_⟩
    rw [←sq,mul_pow,eq_neg_of_add_eq_zero_left v,neg_mul_eq_neg_mul,
      mul_assoc,←mul_pow,unit.mul_val_inv]
    ring

theorem collapse {R : Type} [CommRing R] {u v : R} (hu : -7=u*u) (hv : -19=v*v) :
    (u-v)^4+13*2^2*(u-v)^2+9*2^4=0 := by
  have s : (u-v)^2+(u+v)^2+52=0 := by linear_combination -2*hu - 2*hv
  have p : (u-v)*(u+v)=12 := by linear_combination -hu + hv
  linear_combination (u-v)^2*s - ((u-v)*(u+v)+12)*p

theorem automatic (hn : Nat.Coprime 6 n) (eq : n ∣ form 2 b) : (2*b).Coprime n := by
  have u := (ZMod.isUnit_iff_coprime _ _).mpr (hn.of_dvd_left (by decide : 2 ∣ 6))
  have v := (ZMod.isUnit_iff_coprime _ _).mpr (hn.of_dvd_left (by decide : 3 ∣ 6))
  have t := (v.pow 2).mul (u.pow 4)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr eq
  unfold form at z
  push_cast at z t
  have e : (3:ZMod n)^2*2^4 = (b:ZMod n)*(-((b:ZMod n)^3+52*b)) := by
    linear_combination z
  rw [e] at t
  rw [←ZMod.isUnit_iff_coprime,Nat.cast_mul]
  exact u.mul (isUnit_of_mul_isUnit_left t)

theorem equivalence [NeZero n] (hn : Nat.Coprime 6 n) :
    (IsSquare (-7:ZMod n) ∧ IsSquare (-19:ZMod n)) ↔
      ∃ b : ℕ, b<n ∧ n ∣ form 2 b := by
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨(u-v).val,ZMod.val_lt _,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    unfold form
    push_cast
    rw [ZMod.natCast_zmod_val]
    convert collapse hu hv using 1
    ring
  · rintro ⟨b,_,eq⟩
    exact recover (automatic hn eq) eq

end BitRace.NormOrbit.Twin
