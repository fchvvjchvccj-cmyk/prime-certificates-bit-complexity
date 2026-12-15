import tools.e3.Octave
import BitRace.Replay.SignedCheck

/-! 对照协作端的实际二幂扫描。非平凡平方根处继续平方一次，在取奇因子前拒绝。 -/
namespace BitRace.Replay.Composite.Octave

open BitRace.ShortOrder.Prefix.Shift BitRace.EF.Criterion

variable {s x n m : ℕ}

theorem fourth (h : Sample s x n m) :
    let y := (↑(x^3 : ℕ) : ZMod n)^((n-1)/16)
    y^4 ≠ 1 ∧ y^4 ≠ -1 ∧ y^8 = 1 := by
  obtain ⟨hr,hl,hu⟩ := root h
  have hn := (sizes h).2.2.2.2
  have : NeZero n := ⟨by omega⟩
  have hm := h.low
  dsimp
  rw [← pow_mul,← pow_mul,show (n-1)/16*4 = (n-1)/4 by omega,
    show (n-1)/16*8 = (n-1)/2 by omega]
  refine ⟨?_,?_,power_one_iff.mpr ?_⟩
  · intro eq
    have := power_one_iff.mp eq
    rw [Nat.ModEq,hr,Nat.mod_eq_of_lt (by omega : 1 < n)] at this
    omega
  · intro eq
    have ha := congrArg ZMod.val eq
    rw [← Nat.cast_pow,ZMod.val_natCast,hr] at ha
    have hi : (↑(x^4 : ℕ) : ZMod n) = -1 := by rw [ha,ZMod.natCast_zmod_val]
    have hv : n ∣ x^4+1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,hi,neg_add_cancel]
    have := Nat.le_of_dvd (by omega) hv
    omega
  · rw [Nat.ModEq,(powers h).2.1,Nat.mod_eq_of_lt (by omega : 1 < n)]

theorem halt (h : Sample s x n m) :
    boot n (x^3) ((n-1)/16) 4 = none := by
  have hn := (sizes h).2.2.2.2
  let y := (↑(x^3 : ℕ) : ZMod n)^((n-1)/16)
  obtain ⟨hp,hm,he⟩ : y^4 ≠ 1 ∧ y^4 ≠ -1 ∧ y^8 = 1 := fourth h
  have a : y ≠ 1 := fun h => hp (by rw [h,one_pow])
  have b : y ≠ -1 := fun h => hp (by rw [h]; norm_num)
  have c : y*y ≠ 1 := fun h => hp (by rw [show y^4 = (y*y)^2 by ring,h,one_pow])
  have d : y*y ≠ -1 := fun h => hp (by rw [show y^4 = (y*y)^2 by ring,h]; norm_num)
  have f : (1 : ZMod n) ≠ -1 := by
    intro hx
    have hv : n ∣ 1+1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
      exact neg_eq_iff_add_eq_zero.mp hx.symm
    have := Nat.le_of_dvd (by omega) hv
    omega
  change (if y = 1 then _ else _) = _
  rw [ite_eq_right a]
  change (rise y 4).map _ = none
  simp [rise,b,c,d,show y*y*(y*y) = y^4 by ring,hp,hm,
    show y^4*y^4 = y^8 by ring,he,f]

theorem rejected (h : Sample s x n m) (auth : ℕ → Bool) (l : List BitRace.ShortOrder.Prefix.Shift.Move) :
    check auth n (x^3) ((n-1)/16) 4 l = false := by
  have hn := (sizes h).2.2.2.2
  rw [check,ite_eq_right (by omega : n ≠ 2)]
  split
  · rw [halt h]
  · rfl

end BitRace.Replay.Composite.Octave
