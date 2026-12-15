import BitRace.Replay.TripleRoom

/-! 用同一段定长短字计数。输入只要求单射、取正值和上界。 -/

namespace BitRace.ShortOrder.Triples

open Finset

variable {p w : ℕ} {c : ZMod p} {base : Bits → ℕ} {D : Finset Bits}

def All (w : ℕ) := (univ : Finset (Fin w → Bool)).image List.ofFn

theorem cardinal (w : ℕ) : (All w).card = 2^w := by
  rw [All,card_image_of_injective _ List.ofFn_injective,card_univ,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin]

theorem length {z : Bits} (h : z ∈ All w) : z.length = w := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  rw [List.length_ofFn]

structure Alphabet (base : Bits → ℕ) : Prop where
  inject : Function.Injective base
  size : ∀ z, 0 < base z ∧ base z < 2^(z.length+4)

theorem Alphabet.medium_bad (ok : Alphabet base) (hp : p.Prime) (nz : c ≠ 0)
    (hb : 2048 ≤ p.size) (hw : p.size ≤ 3*w+13 ∧ 2*(w+4) ≤ p.size)
    (len : ∀ z ∈ D, z.length = w)
    (bad : ∀ z ∈ D, orderOf ((base z : ZMod p)*c) ≤ 2^target p.size 32) :
    2*p.size*D.card < 2^w := by
  rw [← card_image_of_injective D ok.inject]
  refine medium_count hp nz hb hw.1 hw.2 ?_ ?_
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    simpa only [len _ hz] using ok.size z
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact bad _ hz

theorem Alphabet.large_bad (ok : Alphabet base) (hp : p.Prime) (nz : c ≠ 0)
    (hb : 131072 ≤ p.size) (hw : p.size ≤ 3*w+13 ∧ 2*(w+4) ≤ p.size)
    (len : ∀ z ∈ D, z.length = w)
    (bad : ∀ z ∈ D, orderOf ((base z : ZMod p)*c) ≤ 2^target p.size 4) :
    2*p.size*D.card < 2^w := by
  rw [← card_image_of_injective D ok.inject]
  refine large_count hp nz hb hw.1 hw.2 ?_ ?_
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    simpa only [len _ hz] using ok.size z
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact bad _ hz

theorem Alphabet.exists_large (ok : Alphabet base) (hp : p.Prime) (nz : c ≠ 0)
    (hb : 131072 ≤ p.size) (hw : p.size ≤ 3*w+13 ∧ 2*(w+4) ≤ p.size) :
    ∃ z : Bits, z.length = w ∧ 2^target p.size 4 < orderOf ((base z : ZMod p)*c) := by
  by_contra! h
  have rare := ok.large_bad (D := All w) hp nz hb hw (fun _ hz => length hz)
    (fun z hz => h z (length hz))
  rw [cardinal] at rare
  exact rare.not_ge (Nat.le_mul_of_pos_left _ (by omega))

theorem plain : Alphabet OrderSample.base := by
  refine ⟨OrderSample.base_inj,fun z => ⟨StackSaving.prepend_pos z Nat.one_pos,?_⟩⟩
  rw [← Nat.size_le,← Nat.size_eq_bits_len,OrderSample.base_bits,List.length_append]
  simp

theorem pays_rate {t : Replay.Tree} (ok : Alphabet base) (hp : p.Prime) (nz : c ≠ 0)
    (hb : 2048 ≤ p.size) (hw : p.size ≤ 3*w+13 ∧ 2*(w+4) ≤ p.size)
    (len : ∀ z ∈ t.bad, z.length = w)
    (bad : ∀ z ∈ t.bad, orderOf ((base z : ZMod p)*c) ≤ 2^target p.size 32) :
    2 * (p.size : ℚ) * (1-t.mass) < 1 := by
  have rare := ok.medium_bad hp nz hb hw len bad
  apply OrderSample.rare (u := t.bad.card) le_rfl
  intro z hz
  rw [len _ hz]
  exact Nat.size_le.mpr rare

end BitRace.ShortOrder.Triples
