import RaceSquareTrace

namespace BitRace.Square
open BitRace.Hidden

theorem minus {n A B M : ℕ} (big : 1<n) (odd : Odd n) (mp : 3≤M)
    (a : 0<A) (b : 0<B) (take : A*B ∣ n+1) (sa : Signs M A) (sb : Signs M B)
    (x : ZMod n) (top : D x (A*B)=2) (ne : (D x B-2)*(D x A-2)≠0)
    (clean : Clean n M) : n.Prime := by
  obtain ⟨p,pr,dv,ma,mb⟩ := visible big take x top ne
  let : Fact p.Prime := ⟨pr⟩
  let K := AlgebraicClosure (ZMod p)
  let f := ZMod.castHom dv (ZMod p)
  let g := algebraMap (ZMod p) K
  let T := g (f x)
  have two : (2:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=2),Ne,CharP.cast_eq_zero_iff K p]
    exact fun h => odd.not_two_dvd_nat (((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h) ▸ dv)
  obtain ⟨d,r⟩ := IsAlgClosed.exists_pow_nat_eq (T^2-4) (by decide : 0<2)
  let z := (T+d)/2
  let v := (T-d)/2
  have add : z+v=T := by unfold z v;field_simp;ring
  have unit : z*v=1 := by unfold z v;field_simp;linear_combination -r
  have stable : (z+v)^p=z+v := by rw [add];unfold T;rw [←map_pow,ZMod.pow_card]
  have good (j : ℕ) : D (f x) j=2 ↔ orderOf z ∣ j := by
    rw [orderOf_dvd_iff_pow_eq_one,← (show Function.Injective g from g.injective).eq_iff,
      (mapTrace g _ _).1,map_ofNat,←show z+v=g (f x) from add,traceD unit]
    have e : z^j*v^j=1 := by rw [←mul_pow,unit,one_pow]
    constructor
    · intro h
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linear_combination z^j*h-e
    · intro h;rw [h,one_mul] at e;rw [h,e];ring
  have dr := (good (A*B)).mp (by rw [←(mapTrace f _ _).1,top,map_ofNat])
  have side := Nat.modEq_zero_iff_dvd.mpr (dr.trans take)
  have lane : p ≡ 1 [MOD orderOf z] ∨ p ≡ n [MOD orderOf z] := by
    rcases sign unit stable with l|l
    · exact Or.inl ((Nat.modEq_iff_dvd' pr.one_lt.le).mpr l).symm
    · exact Or.inr (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
        ((Nat.modEq_zero_iff_dvd.mpr l).trans side.symm))
  apply sound big mp (Nat.mul_pos a b) a b dvd_rfl sa sb pr dv dr lane (Or.inr side) _ _ clean
  · rw [Nat.mul_div_cancel_left _ a,←good];exact ma
  · rw [Nat.mul_div_cancel _ b,←good];exact mb

end BitRace.Square
