import RaceRadixBand

/-! 六个泰勒同余共用一份碰撞证书。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Radix.Band
open Twist.Six
variable {n x y F U V r : ℕ}
variable {a b c d e f g : ℕ}

theorem short (fp : 0<F) (n r : ℕ)
    (size : F^21<(a+1)*(b+1)*(c+1)*(d+1)*(e+1)*(f+1)*(g+1))
    (budget : a*V^2+b*V+c+d*U+e*U^2+f*U^3+g*U^4<F^6) :
    ∃ z : Vec, z≠0 ∧ valid z n F r ∧ weight z U V<(F:ℤ)^6 := by
  let : NeZero F := ⟨by omega⟩
  let key : Box a b c d e f g → ZMod (F^6) × ZMod (F^5) × ZMod (F^4) ×
      ZMod (F^3) × ZMod (F^2) × ZMod F :=
    fun t => (poly (vec t) n r,j1 (vec t) n r,j2 (vec t) r,j3 (vec t) r,j4 (vec t) r,j5 (vec t) r)
  have card : Fintype.card (ZMod (F^6) × ZMod (F^5) × ZMod (F^4) ×
      ZMod (F^3) × ZMod (F^2) × ZMod F)<Fintype.card (Box a b c d e f g) := by
    simp only [Box,Fintype.card_prod,ZMod.card,Fintype.card_fin]
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using size
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key card
  refine ⟨vec y-vec x,sub_ne_zero.mpr (fun h => ne (distinct h.symm)),⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst eq)).dvd
    rw [Nat.cast_pow] at h
    convert h using 1
    simp only [poly,Prod.fst_sub,Prod.snd_sub];ring
  · have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst (congrArg Prod.snd eq))).dvd
    rw [Nat.cast_pow] at h
    convert h using 1
    simp only [j1,Prod.fst_sub,Prod.snd_sub];ring
  · have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd eq)))).dvd
    rw [Nat.cast_pow] at h
    convert h using 1
    simp only [j2,Prod.fst_sub,Prod.snd_sub];ring
  · have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd eq))))).dvd
    rw [Nat.cast_pow] at h
    convert h using 1
    simp only [j3,Prod.fst_sub,Prod.snd_sub];ring
  · have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd eq)))))).dvd
    rw [Nat.cast_pow] at h
    convert h using 1
    simp only [j4,Prod.fst_sub,Prod.snd_sub];ring
  · have h := ((ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd eq)))))).dvd
    convert h using 1
    simp only [j5,Prod.fst_sub,Prod.snd_sub];ring
  · have bound : (a:ℤ)*(V:ℤ)^2+b*(V:ℤ)+c+d*(U:ℤ)+e*(U:ℤ)^2+f*(U:ℤ)^3+g*(U:ℤ)^4<(F:ℤ)^6 := by
      exact_mod_cast budget
    apply lt_of_le_of_lt _ bound
    unfold weight
    simp only [vec,Prod.fst_sub,Prod.snd_sub]
    gcongr <;> apply Quartic.diff

end BitRace.OrbitEnd.Joint.SumGate.Radix.Band
