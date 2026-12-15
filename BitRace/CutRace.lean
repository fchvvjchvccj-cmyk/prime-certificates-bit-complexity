import BitRace.Replay.BoxStop

/-! 短关系预筛。稀少性对各大模数成立，包括素数幂。 -/
namespace BitRace.AffineBox.Cut

variable {n R : ℕ}

theorem few_stops (hb : 2048 ≤ n.size) (cop : n.Coprime R)
    {D : Finset Bits} (len : ∀ z ∈ D, z.length = WordScan.width n.size)
    (bad : ∀ z ∈ D, reject n (Marked.base z) R (side n.size) = true) :
    2^(n.size/32)*D.card < 2^WordScan.width n.size :=
  count_bound hb (collision_count (R := R) hb len fun z hz =>
    (reject_iff (below hb) cop).mp (bad z hz))

theorem survives (hb : 2048 ≤ n.size) (cop : n.Coprime R) :
    ∃ z : Bits, z.length = WordScan.width n.size ∧
      reject n (Marked.base z) R (side n.size) = false := by
  let d := WordScan.width n.size
  let D := Finset.univ.image (EF.Criterion.LargeOrder.tape d)
  by_contra! fail
  have len (z) (h : z ∈ D) : z.length = WordScan.width n.size := by
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
    exact EF.Criterion.LargeOrder.length _
  have count := few_stops hb cop len (fun z h => Bool.eq_true_of_not_eq_false (fail z (len z h)))
  have eq : D.card = 2^d := by
    rw [show D = Finset.univ.image (EF.Criterion.LargeOrder.tape d) from rfl,
      Finset.card_image_of_injective _ (EF.Criterion.LargeOrder.tape_inj d),Finset.card_univ,
      Fintype.card_fin]
  rw [eq] at count
  exact count.not_ge (Nat.le_mul_of_pos_left _ (by positivity))

theorem proper_failure (hb : 2048 ≤ n.size) (cop : n.Coprime R) (comp : ¬ n.Prime) :
    ∃ z : Bits, z.length = WordScan.width n.size ∧
      Separate n (Marked.base z) R (side n.size) ∧
      ¬ Separate n.minFac (Marked.base z) R (side n.size) ∧
      sizeTest n (Marked.base z) R = false := by
  obtain ⟨z,len,stop⟩ := survives hb cop
  have big : 1 < n := by
    by_contra! small
    have : n.size ≤ 1 := Nat.size_le.mpr (by omega)
    omega
  have sep : Separate n (Marked.base z) R (side n.size) := by
    by_contra no
    exact Bool.false_ne_true (stop.symm.trans ((reject_iff (below hb) cop).mpr no))
  refine ⟨z,len,sep,?_,Bool.eq_false_iff.mpr fun yes => comp (checked yes)⟩
  intro ok
  have prime := Nat.minFac_prime (show n ≠ 1 by omega)
  have low := grid_bound prime (cop.of_dvd_left (Nat.minFac_dvd n)) ok
  have high := Nat.minFac_sq_le_self (by omega : 0 < n) comp
  have up := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ (side n.size)) 2) 2
  rw [← pow_mul] at up
  exact (fits n).not_ge (up.trans ((Nat.pow_le_pow_left low 2).trans high))

/-- 小回归例。只对整模数查碰撞会错误接受 17 的平方。 -/
theorem square_sample :
    289 = 17^2 ∧ ¬ Nat.Prime 289 ∧ reject 289 131 65536 8 = false ∧
      Nat.gcd 289 (131+5*65536) = 17 := by
  refine ⟨rfl,?_,?_,by decide +kernel⟩
  · exact fun hp => (show (17:ℕ) ≠ 1 by decide)
      ((hp.eq_one_or_self_of_dvd 17 (by decide)).resolve_right (by decide))
  · have e : (131 : ZMod 289)*(65536 : ZMod 289)⁻¹ = 80 := by
      have unit : (65536 : ZMod 289)*(65536 : ZMod 289)⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one 65536 (by decide)
      have h : (131 : ZMod 289) = 80*65536 := by decide +kernel
      rw [h,mul_assoc,unit,mul_one]
    change probe ((131 : ZMod 289)*(65536 : ZMod 289)⁻¹) 8 = false
    rw [e]
    decide +kernel

end BitRace.AffineBox.Cut
