import BitRace.Replay.HighOrder

/-! A fixed marker at both ends of a random base. No filtering or
resampling, and no exceptional zero or all-ones word. -/
namespace BitRace.Marked

open WordScan

def base (z : Bits) := 8 * OrderSample.base z + 3

theorem injective : Function.Injective base := by
  intro z w eq
  unfold base at eq
  exact OrderSample.base_inj (by omega)

theorem bits (z : Bits) :
    (base z).bits.reverse = true :: (z.reverse ++ [false,true,true]) := by
  have hz : 0 < OrderSample.base z := StackSaving.prepend_pos z Nat.one_pos
  have aux : base z = StackSaving.prepend [true,true,false] (OrderSample.base z) := by
    simp [base, StackSaving.prepend, Nat.bit]
    omega
  rw [aux, StackSaving.prepend_bits _ hz, OrderSample.base_bits]
  simp

theorem interval (z : Bits) :
    2^(z.length+3) ≤ base z ∧ base z < 2^(z.length+4) := by
  have sz : (base z).size = z.length + 4 := by
    rw [← Nat.size_eq_bits_len, ← List.length_reverse, bits]
    simp
  exact ⟨Nat.lt_size.mp (by omega),Nat.size_le.mp sz.le⟩

theorem residue (z : Bits) : base z % 8 = 3 := by unfold base; omega

theorem no_power (z : Bits) (r : ℕ) : base z ≠ 2^r := by
  have h := residue z
  by_cases hr : 3 ≤ r
  · rw [show r = 3+(r-3) by omega, pow_add]
    omega
  interval_cases r <;> omega

theorem no_cube {n : ℕ} {z : Bits} (len : z.length = width n.size) :
    n+1 < (base z)^3 := by
  have low := (interval z).1
  have b : n.size < (z.length+3)*3 := by unfold width at len; omega
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) b
  rw [pow_mul] at lt
  exact lt_of_le_of_lt (Nat.lt_size_self n) (lt.trans_le (Nat.pow_le_pow_left low _))

theorem square_fits {n : ℕ} (hb : 2048 ≤ n.size) : (2^(width n.size+4))^2 ≤ n := by
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (show (width n.size+4)*2 ≤ n.size-1 by
    unfold width; omega)).trans (Nat.lt_size.mp (by omega))

open ShortOrder Finset

theorem scaled_rare {p : ℕ} (hp : p.Prime) (hb : 131072 ≤ p.size) (s : ZMod p) (hs : s ≠ 0)
    {D : Finset Bits} (len : ∀ z ∈ D, z.length = width p.size)
    (bad : ∀ z ∈ D, orderOf ((base z : ZMod p)*s) ≤ 2^height p.size) :
    2 * p.size * D.card < 2^width p.size := by
  rw [← card_image_of_injective D injective]
  apply scaled_count hp hb (square_fits (by omega)) s hs
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have lo := (interval z).1
    have hi := (interval z).2
    rw [len z hz] at hi
    exact ⟨lt_of_lt_of_le (by positivity) lo,hi⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact bad z hz

end BitRace.Marked
