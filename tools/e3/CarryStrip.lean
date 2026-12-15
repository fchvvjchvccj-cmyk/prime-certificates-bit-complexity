import tools.e3.CarrySweep
import RaceStripScan

/-! 将第七轮的余类筛直接前置于稀疏投影。证明两行四个候选全部落空。 -/
namespace BitRace.Replay.Composite.CarryTrap.Escape

open BitRace.PlusTrace BitRace.PlusTrace.Strip
variable {a n F s : ℕ}

private theorem front (ha : 8 ≤ a) (hn : n = 8*a^3+4*a+1) (hf : F = 4*a) :
    probe n (F^2) 1 1 true (F+2) = false ∧
    probe n (F^2) 1 1 true (F+2+F^2) = false := by
  have sq0 : 8*a ≤ a^2 := by nlinarith
  have cu : 8*a^2 ≤ a^3 := by nlinarith [Nat.mul_le_mul_right (a^2) ha]
  have lt : (F+2)^2 < 4*1*1*n := by rw [hn,hf]; nlinarith
  have lo : (16*a^2+3*a+2)^2+4*1*1*n < (F+2+F^2)^2 := by
    rw [hn,hf];nlinarith
  have hi : (F+2+F^2)^2 < (16*a^2+3*a+2+1)^2+4*1*1*n := by
    rw [hn,hf];nlinarith
  have no (y : ℕ) : y*y ≠ (F+2+F^2)^2 - 4*1*1*n := by
    intro eq
    rcases le_or_gt y (16*a^2+3*a+2) with h|h
    · have := Nat.pow_le_pow_left h 2
      rw [sq y] at this
      omega
    · have := Nat.pow_le_pow_left (show 16*a^2+3*a+2+1 ≤ y by omega) 2
      rw [sq y] at this
      omega
  constructor
  · simp only [probe,admit,ite_true,decide_eq_false lt.not_ge,Bool.false_and]
    rfl
  · simp only [probe,ite_true]
    split
    · contradiction
    split
    · simp only [Bool.and_eq_false_iff,beq_eq_false_iff_ne]
      exact .inl (no _)
    · rfl

private theorem back (hf : 18 < F) (hn : 8*n = F^3+8*F+8) :
    probe n (F^2) 0 F false (F^2-F) = false ∧
    probe n (F^2) 0 F false (F^2-F+F^2) = false := by
  have le : F ≤ F^2 := by nlinarith
  have div : (F^2-F)/F = F-1 := by
    rw [sq,← Nat.mul_sub_one,Nat.mul_div_cancel_left _ (by omega)]
  have no : ¬ F-1 ∣ n := by
    intro h
    have eq : 8*n = (F-1)*(F^2+F+9)+17 := by
      rw [hn]; zify [show 1 ≤ F by omega]; ring
    have h' := h.trans (dvd_mul_left n 8)
    rw [eq,Nat.dvd_add_right (dvd_mul_right _ _)] at h'
    have := Nat.le_of_dvd (by decide : 0 < 17) h'
    omega
  have l : Strip.gap (F^2-F) (F^2) = F := by unfold Strip.gap;omega
  have r : Strip.gap (F^2-F+F^2) (F^2) = F^2-F := by unfold Strip.gap;omega
  simp [probe,l,r,Band.proper,Nat.div_self (by omega : 0 < F),div,no]

theorem two_rows (ha : 8 ≤ a) (hn : n = 8*a^3+4*a+1) (hf : F = 4*a)
    (he : n = F^2*s+F+1) : Strip.sieve F n = false := by
  have big : 18 < F := by omega
  have h0 : n%F = 1 := by
    rw [he,sq,mul_assoc, Nat.add_assoc,add_comm,Nat.add_mul_mod_self_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < F)]
  have b1 : base F n 1 1 true = F+2 := by
    have ht : F+2 < F^2 := by nlinarith
    have e : (1:ℤ)+1*n = (F+2:ℤ)+↑s*F^2 := by rw [he];push_cast;ring
    simp only [base,signed,ite_true,Nat.cast_one,e,Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht)]
    omega
  have b0 : base F n 0 F false = F^2-F := by
    have lt : F < F^2 := by nlinarith
    have e : (0:ℤ) + -(F:ℤ)*n = (F^2-F:ℤ) + (-(F:ℤ)*s-2)*F^2 := by
      rw [he];push_cast;ring
    simp only [base,signed,Bool.false_eq_true,ite_false,Nat.cast_zero,e,Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (by exact sub_nonneg.mpr (by exact_mod_cast lt.le))
      (by omega)]
    rw [← Nat.cast_pow,← Nat.cast_sub lt.le,Int.toNat_natCast]
  have r1 : row F n 1 1 true = false := by
    rw [row,b1];exact Bool.or_eq_false_iff.mpr (front ha hn hf)
  have r0 : row F n 0 F false = false := by
    rw [row,b0];exact Bool.or_eq_false_iff.mpr (back big (by rw [hn,hf];ring))
  have aux (i : ℕ) : Strip.run F n i 1 0 1 F false = false := by
    cases i <;> simp [Strip.run,r0]
  unfold sieve
  rw [h0]
  generalize 2*F.size = j
  cases j <;> simp [Strip.run,r1,Nat.mod_one,aux]

theorem strip_miss {u : ℕ} (hu : 4 ≤ u) : Strip.sieve (2^(u+1)) (f u) = false := by
  let a := 2^(u-1)
  have ha : 8 ≤ a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ u-1)
  have he : 2^u = 2*a := by unfold a;rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have eq : f u = 8*a^3+4*a+1 := by rw [f,he];ring
  have hf : 2^(u+1) = 4*a := by rw [pow_succ,he];ring
  refine two_rows (s := 2^(u-2)) ha eq hf ?_
  rw [eq,hf,show a = 2*2^(u-2) by unfold a;rw [← pow_succ',show u-2+1=u-1 by omega]]
  ring

/-- 同一个合数、同一个标记字上同时发生，两个筛均在投影之前。 -/
theorem joint {M W : ℕ} (hm : 131072 ≤ M) (hw : Odd W) (b : ℕ) :
    ∃ u z, M ≤ u ∧ b < (f u).size ∧ (f u).Coprime W ∧ ¬ (f u).Prime ∧
      gate (u+1) (2*u-1) = false ∧ Strip.sieve (2^(u+1)) (f u) = false ∧
      LiveReuse.Bad M (f u) z ∧
      let k := loss (f u).size
      let y := (LiveReuse.value (f u) z : ZMod (f u))^exponent u k
      BitRace.ShortOrder.Prefix.Shift.rise y (k+1) = none ∧
        902 ≤ squares y (k+1) ∧ 902 ≤ u-k := by
  obtain ⟨u,z,hu,hb,cp,np,no,bad,h⟩ := Clock.late hm hw b
  exact ⟨u,z,hu,hb,cp,np,no,strip_miss (by omega),bad,h⟩

end BitRace.Replay.Composite.CarryTrap.Escape
