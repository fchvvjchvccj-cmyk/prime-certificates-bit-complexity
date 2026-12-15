import BitRace.Replay.RootPower

/-! 所有原像等长，同一非零缩放。固定幂核可以覆盖原前筛及投影两处的失败。 -/

namespace BitRace.ShortOrder.Triples
open Finset
open scoped Pointwise

variable {p b d H B Q w h r : ℕ} {A : Finset ℕ} {c : ZMod p}


structure PowerRoom (b h w r D : ℕ) : Prop where
  short : 2*(w+4) ≤ b
  fit : (w+4)*2^h < b
  save : toll b h r*2^h + D ≤ w*2^h

theorem root_rate (hp : p.Prime) (hd : 0<d) (nz : c ≠ 0)
    (room : PowerRoom p.size h w r d.size)
    (small : ∀ x ∈ A, 0 < x ∧ x < 2^(w+4))
    (bad : ∀ x ∈ A, ((x : ZMod p)*c)^d = 1) :
    2*p.size*2^r*A.card < 2^w := by
  let light (x : ℕ) := x.divisors.card ≤ 2^r*threshold p.size
  have a := light_root (A := A.filter light) hp hd nz (fun _ h => (mem_filter.mp h).2)
    (fun _ h => small _ (mem_filter.mp h).1) (fun _ h => bad _ (mem_filter.mp h).1)
    room.fit room.save
  have b := heavy_spare (r := r) (A := A.filter (fun x => ¬ light x)) room.short
    (fun _ h => small _ (mem_filter.mp h).1) (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
  rw [← card_filter_add_card_filter_not light,mul_add]
  rw [mul_assoc 4,mul_assoc 4] at a b
  rw [mul_assoc 2,mul_assoc 2,mul_assoc 2]
  omega

theorem marked_root {D : Finset Bits} (hp : p.Prime) (hd : 0<d) (nz : c ≠ 0)
    (room : PowerRoom p.size h w r d.size)
    (len : ∀ z ∈ D, z.length = w)
    (bad : ∀ z ∈ D, ((Marked.base z : ZMod p)*c)^d = 1) :
    2*p.size*2^r*D.card < 2^w := by
  rw [← card_image_of_injective D Marked.injective]
  apply root_rate hp hd nz room
  · intro x h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨lo,hi⟩ := Marked.interval z
    rw [len z hz] at hi
    exact ⟨lt_of_lt_of_le (by positivity) lo,hi⟩
  · intro x h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact bad z hz

theorem either_kernel {D : Finset Bits} (hp : p.Prime) (hd : 0<d) (nz : c ≠ 0)
    (room : PowerRoom p.size h w r (d.size+4)) (len : ∀ z ∈ D, z.length = w)
    (bad : ∀ z ∈ D, ((Marked.base z : ZMod p)*c)^12 = 1 ∨
      ((Marked.base z : ZMod p)*c)^d = 1) :
    2*p.size*2^r*D.card < 2^w := by
  have size : (d*12).size ≤ d.size+4 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self d) (by decide : 0<12)).trans_le
      (Nat.mul_le_mul_left _ (by decide))
  have cap := room.save
  apply marked_root hp (Nat.mul_pos hd (by decide : 0<12)) nz
    (h := h) ⟨room.short,room.fit,by omega⟩ len
  intro z hz
  rcases bad z hz with a|b
  · rw [mul_comm d,pow_mul,a,one_pow]
  · rw [pow_mul,b,one_pow]

end BitRace.ShortOrder.Triples
