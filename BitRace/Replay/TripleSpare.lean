import BitRace.Replay.TripleJob

/-! 减少可用随机位时必须同时控制轻字和重字。
    把约数阈值放大 2^r 以获得低阶例外的同量级额外节省。 -/

namespace BitRace.ShortOrder.Triples

open Finset

variable {p b w D r : ℕ} {A : Finset ℕ} {c : ZMod p}

theorem heavy_spare (room : 2*(w+4) ≤ b)
    (small : ∀ x ∈ A, 0 < x ∧ x < 2^(w+4))
    (heavy : ∀ x ∈ A, 2^r*threshold b < x.divisors.card) :
    4*b*2^r*A.card ≤ 2^w := by
  have total : 2^r*threshold b*A.card ≤ (w+4)*2^(w+4) := by
    apply le_trans _ (mean small)
    rw [mul_comm _ A.card,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun x hx => (heavy x hx).le)
  have hd : 32*b^2 ≤ threshold b := by
    unfold threshold
    rw [pow_add,mul_comm 2 b.size,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_size_self b).le _)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<8*b)
  calc
    _ = 2^r*(32*b^2)*A.card := by ring
    _ ≤ _ := (Nat.mul_le_mul_right A.card (Nat.mul_le_mul_left _ hd)).trans total
    _ = 8*(2*(w+4))*2^w := by rw [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room)

theorem light_spare (hp : p.Prime) (nz : c ≠ 0) (room : 2*(w+4) ≤ p.size)
    (tax : ∀ x ∈ A, x.divisors.card ≤ 2^r*threshold p.size)
    (small : ∀ x ∈ A, 0 < x ∧ x < 2^(w+4))
    (bad : ∀ x ∈ A, orderOf ((x : ZMod p)*c) ≤ 2^D)
    (save : trade p.size w (D+8*r) 13 8532) :
    4*p.size*2^r*A.card < 2^w := by
  let j := 3*(w+4)+1-p.size
  have low : 2^(p.size-1) ≤ p := Nat.lt_size.mp (by omega)
  have fit : (2^(w+4))^3 ≤ 2^j*p := by
    apply le_trans _ (Nat.mul_le_mul_left _ low)
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold j;omega)
  have lt : 2^(w+4) ≤ p := (Nat.pow_le_pow_right (by decide) (by omega)).trans low
  have card := groups hp nz small tax lt bad fit
  have scale : 4*p.size*2^r ≤ 2^(2+p.size.size+r) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.lt_size_self _).le)
  have first : (4*p.size*2^r*A.card)^3 ≤ 2^(expense p.size (D+8*r)+j)*(p-1).divisors.card^3 := by
    rw [mul_pow]
    apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left scale _) card)
    unfold threshold expense
    rw [← mul_assoc,← pow_add,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    apply le_of_eq
    ring_nf
  have tau : (p-1).divisors.card^13 ≤ 2^(8532+p.size) := by
    rw [pow_add]
    exact (tau_thirteen _).trans (Nat.mul_le_mul_left _
      ((Nat.sub_le p 1).trans (Nat.lt_size_self _).le))
  have last : (4*p.size*2^r*A.card)^(3*13) < (2^w)^(3*13) := by
    rw [pow_mul]
    apply lt_of_le_of_lt (Nat.pow_le_pow_left first 13)
    rw [mul_pow, pow_right_comm (p-1).divisors.card]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tau 3))
    rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) save
  exact lt_of_not_ge fun h => last.not_ge (Nat.pow_le_pow_left h _)

theorem ample (hb : 131072 ≤ b) (hr : 4096*r ≤ b) :
    trade b (WordScan.width b) (target b 4+8*r) 13 8532 := by
  have := linear_size (m := 131072) (j := 18) (k := 7200) (by decide) (by decide) (by decide) hb
  unfold trade expense target WordScan.width
  omega

theorem spare (hp : p.Prime) (nz : c ≠ 0) (hb : 131072 ≤ p.size)
    (hr : 4096*r ≤ p.size) (small : ∀ x ∈ A, 0 < x ∧ x < 2^(WordScan.width p.size+4))
    (bad : ∀ x ∈ A, orderOf ((x : ZMod p)*c) ≤ 2^target p.size 4) :
    2*p.size*2^r*A.card < 2^WordScan.width p.size := by
  let light (x : ℕ) := x.divisors.card ≤ 2^r*threshold p.size
  have room := (ordinary (by omega : 2048 ≤ p.size)).2
  have a := light_spare (A := A.filter light) hp nz room (fun _ h => (mem_filter.mp h).2)
    (fun _ h => small _ (mem_filter.mp h).1) (fun _ h => bad _ (mem_filter.mp h).1) (ample hb hr)
  have b := heavy_spare (r := r) (A := A.filter (fun x => ¬ light x)) room
    (fun _ h => small _ (mem_filter.mp h).1) (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
  rw [← card_filter_add_card_filter_not light,mul_add]
  rw [mul_assoc 4,mul_assoc 4] at a b
  rw [mul_assoc 2,mul_assoc 2,mul_assoc 2]
  omega

theorem spare_words {D : Finset Bits} (hp : p.Prime) (nz : c ≠ 0) (hb : 131072 ≤ p.size)
    (hr : 4096*r ≤ p.size) (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, orderOf ((Marked.base z : ZMod p)*c) ≤ 2^target p.size 4) :
    2*p.size*2^r*D.card < 2^WordScan.width p.size := by
  rw [← card_image_of_injective D Marked.injective]
  apply spare hp nz hb hr
  · intro x h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨lo,hi⟩ := Marked.interval z
    rw [len z hz] at hi
    exact ⟨lt_of_lt_of_le (by positivity) lo,hi⟩
  · intro x h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact bad z hz

end BitRace.ShortOrder.Triples
