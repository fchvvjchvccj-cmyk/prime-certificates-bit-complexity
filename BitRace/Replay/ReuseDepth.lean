import BitRace.Replay.ReuseLength
import BitRace.EF.Criterion.Wide
import BitRace.EF.Criterion.ChainBudget

/-! A request lower bound counts the exponent even when its matched
residue is minus one, or when a different base is used for the lift. -/
namespace BitRace.ShortOrder.Prefix.Reuse
open Replay EF.Criterion

variable {n m K N C t : ℕ} {r : Report}

/-- The exponent may be applied to a previously computed residue.
We ask only for a length bound on each individual exponent. -/
def Depth (r : Report) (m : ℕ) : Prop := ∀ d ∈ r.powers, d ≤ 2^m

theorem from_chain {v : List ℕ} (chain : Chain v) (req : ∀ d ∈ r.powers, d ∈ v) :
    Depth r (v.length-1) := by
  intro d hd
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (req d hd)
  have lt := (List.getElem?_eq_some_iff.mp hi).choose
  exact (chain.exponent_le _ _ hi).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem from_binary (calls : ∀ d ∈ r.powers, Binary.calls d ≤ m) : Depth r m := by
  intro d hd
  exact (Shared.calls_cover _).trans (Nat.pow_le_pow_right (by decide) (calls d hd))

theorem Large.depth (large : Large n r) (made : Depth r m) : n.size ≤ 2*m+2 := by
  obtain ⟨d,mem,ge⟩ := large
  have le := ge.trans (Nat.pow_le_pow_left (made d mem) 2)
  rw [← pow_mul,mul_comm m] at le
  apply Nat.size_le.mpr
  rw [pow_add]
  have : 0 < (2:ℕ)^(2*m) := by positivity
  omega

theorem two_passes (hb : 65 ≤ n.size) (hc : C ≤ n.size)
    (large : Large n r) (made : Depth r m) (pay : 2*m*n.size ≤ t) :
    CM.V n.size + C < t ∧ CM.U n.size + C < t := by
  have le := Nat.mul_le_mul_right n.size (large.depth made)
  have hi : CM.U n.size+C < t := by
    nlinarith only [le,pay,hc,CM.U_upper n.size,Nat.mul_le_mul_right n.size hb,
      (show 0 < n.size by omega)]
  exact ⟨lt_of_le_of_lt (Nat.add_le_add_right (CM.V_le_U _) _) hi,hi⟩

theorem repeated_mont (hk : 0 < K) (hn : 0 < n) (hR : 4*n ≤ (2^K)^N)
    (hb : 65 ≤ n.size) (fit : K+20 ≤ 10*n.size) (hc : C ≤ n.size)
    (large : Large n r) (made : Depth r m) (pay : m*Mont.action K N ≤ t) :
    CM.V n.size + C < t ∧ CM.U n.size + C < t := by
  have step := large.depth made
  have paid : n.size^2 ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ ≤ 20*m*n.size^2 := Nat.mul_le_mul_right _ (by omega)
      _ = m*(20*n.size^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left m (Mont.action_lower hn hR)
      _ = K * (m*Mont.action K N) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ pay
  have hi : CM.U n.size+C < t := by
    nlinarith only [paid,hc,CM.U_upper n.size,Nat.mul_le_mul_right n.size hb,
      (show 0 < n.size by omega)]
  exact ⟨lt_of_le_of_lt (Nat.add_le_add_right (CM.V_le_U _) _) hi,hi⟩

/-- The conditional cost obstruction has a relevant large-order input
at every sufficiently large prime, independently of the continuation. -/
theorem word_exists (K : ℕ) (hp : n.Prime) (hb : 131072 ≤ n.size) :
    ∃ z : Bits, z.length = WordScan.width n.size ∧ Dispatch.high K n z := by
  let d := WordScan.width n.size
  let D := Finset.univ.image (LargeOrder.tape d)
  have len (z : Bits) (hz : z ∈ D) : z.length = WordScan.width n.size := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact LargeOrder.length _
  by_contra! fail
  have bad (z) (hz : z ∈ D) :
      orderOf ((Marked.base z : ZMod n)*Dispatch.scale K n) ≤ 2^height n.size :=
    le_of_not_gt (fail z (len z hz))
  have count := Marked.scaled_rare hp hb _ (Dispatch.scale_ne hp (by omega) K) len bad
  have eq : D.card = 2^d := by
    rw [show D = Finset.univ.image (LargeOrder.tape d) from rfl,
      Finset.card_image_of_injective _ (LargeOrder.tape_inj d),Finset.card_univ,Fintype.card_fin]
  rw [eq] at count
  exact count.not_ge (Nat.le_mul_of_pos_left _ (by omega))

end BitRace.ShortOrder.Prefix.Reuse
