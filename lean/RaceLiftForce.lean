import RaceLiftGates

/-! 六次条件迫使所有素因子满足放大的同一侧余类限制。 -/
namespace BitRace.PlusTrace.Lift

variable {n a s w d r : ℕ}

theorem forceUp (hd : d.Prime) (hd₂ : 2 < d) (hv : d ∣ n)
    (hn : n+1 = scale s r*w) (hg : (up n a s r w)^2 = 3) :
    scale s r ∣ d-1 ∨ scale s r ∣ d+1 := by
  have : Fact d.Prime := ⟨hd⟩
  let L := AlgebraicClosure (ZMod d)
  let A := (a : L)
  have h₂ : (2:L) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := L) (n := 2), Ne, CharP.cast_eq_zero_iff L d]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hd₂
  have h₃ : (3:L) ≠ 0 := by
    have ht : 3 ∣ n+1 := by
      rw [hn,scale];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _
    rw [← Nat.cast_ofNat (R := L) (n := 3), Ne, CharP.cast_eq_zero_iff L d]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    have hh : d=3 := by omega
    rw [hh] at hv
    omega
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (A^2-4) (by decide : 0 < 2)
  let v := (A+b)/2
  let z := (A-b)/2
  have hi : v*z=1 := by unfold v z;field_simp;linear_combination -hb
  have hs : v+z=(a:L) := by unfold v z;field_simp;ring
  let f := (algebraMap (ZMod d) L).comp (ZMod.castHom hv (ZMod d))
  let i := index s r w
  have hm : (v^i+z^i)^2=3 := by
    have ht := congrArg f hg
    rw [map_pow,up,(pair_map f _ _).1,map_natCast,← hs,pair_eq hi,map_ofNat] at ht
    exact ht
  have hq : v^i*z^i=1 := by rw [← mul_pow,hi,one_pow]
  have hx := squareRoot hq hm
  rw [← pow_mul v i 2,show i*2=index (s+1) r w by unfold i index;rw [pow_succ];ring] at hx
  have hf : (a:L)^d = (a:L) := by
    have h := congrArg (algebraMap (ZMod d) L) (ZMod.pow_card (a : ZMod d))
    simpa only [map_pow,map_natCast] using h
  rw [← hs,add_pow_char] at hf
  have hvd : v^d*z^d = 1 := by rw [← mul_pow,hi,one_pow]
  have hcase : (v^d-v)*(v^d-z) = 0 := by linear_combination v^d*hf - hvd + hi
  rcases mul_eq_zero.mp hcase with hh|hh
  · left
    apply six (x := v) (w := w) h₂ h₃ hx
    apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hi)
    rw [← pow_succ,Nat.sub_add_cancel hd.one_lt.le,one_mul]
    exact sub_eq_zero.mp hh
  · right
    apply six (x := v) (w := w) h₂ h₃ hx
    rw [pow_succ,sub_eq_zero.mp hh,mul_comm,hi]

theorem forceDown (hd : d.Prime) (hd₂ : 2 < d) (hv : d ∣ n)
    (hn : n = scale s r*w+1) (hw : 0 < w)
    (hg : (down n a s r w)^2+1 = down n a s r w) : scale s r ∣ d-1 := by
  have : Fact d.Prime := ⟨hd⟩
  have ht := congrArg (ZMod.castHom hv (ZMod d)) hg
  simp only [down,map_add,map_one,map_pow,map_natCast] at ht
  have ha : (a:ZMod d) ≠ 0 := by
    intro hh
    rw [hh,zero_pow (show index (s+1) r w ≠ 0 by unfold index;positivity)] at ht
    simp at ht
  have h₂ : (2:ZMod d) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod d) (n := 2), Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hd₂
  have h₃ : (3:ZMod d) ≠ 0 := by
    have hk : 3 ∣ scale s r*w := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _
    rw [← Nat.cast_ofNat (R := ZMod d) (n := 3), Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    have hh : d=3 := by omega
    rw [hh] at hv
    omega
  exact six (w := w) h₂ h₃ ht (ZMod.pow_card_sub_one_eq_one ha)

end BitRace.PlusTrace.Lift
