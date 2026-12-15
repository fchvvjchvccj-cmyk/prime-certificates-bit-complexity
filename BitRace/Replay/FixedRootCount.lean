import BitRace.Replay.TripleJob

/-! 所有坏字同属一个根集合时，三元积计数不再损失 τ(p−1)。
    只须容忍对数个二进制层级的缺失，不必分解余因子。 -/

namespace BitRace.ShortOrder.Triples

open Finset

variable {p w u : ℕ} {c : ZMod p} {A : Finset ℕ} {base : Bits → ℕ} {D : Finset Bits}

def loss (b : ℕ) := 44+13*b.size

theorem fixed_light (hp : p.Prime) (nz : c ≠ 0) (hw : p.size ≤ 3*w+13)
    (hu : 0 < u) (short : u * 2^loss p.size < 2^p.size)
    (g : Light p u (2^(w+4)) (threshold p.size) c A) :
    4*p.size*A.card < 2^w := by
  let j := 3*(w+4)+1-p.size
  have pos : 0 < p.size := Nat.lt_size.mpr hp.pos
  have low : 2^(p.size-1) ≤ p := Nat.lt_size.mp (by omega)
  have fit : (2^(w+4))^3 ≤ 2^j*p := by
    apply le_trans _ (Nat.mul_le_mul_left _ low)
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold j;omega)
  have scale : 4*p.size ≤ 2^(2+p.size.size) := by
    rw [pow_add];exact Nat.mul_le_mul_left _ (Nat.lt_size_self _).le
  have big : loss p.size < p.size :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hu) short)
  let d := p.size-loss p.size
  have extra : u < 2^d := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^loss p.size)
    rw [← pow_add,Nat.sub_add_cancel big.le]
    exact short
  have card := g.cube hp hu nz fit
  have bound : (4*p.size*A.card)^3 < (2^w)^3 := by
    rw [mul_pow]
    apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left scale _) card)
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left extra (by positivity : 0 < 2^j))
        (by unfold threshold;positivity : 0 < threshold p.size ^ 5))
      (by positivity : 0 < (2^(2+p.size.size))^3))
    unfold threshold
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold j d loss
    unfold loss at big
    omega
  exact lt_of_not_ge fun h => bound.not_ge (Nat.pow_le_pow_left h _)

theorem fixed_count (hp : p.Prime) (nz : c ≠ 0) (hw : p.size ≤ 3*w+13)
    (room : 2*(w+4) ≤ p.size) (hu : 0 < u)
    (short : u * 2^loss p.size < 2^p.size) (small : ∀ x ∈ A, 0 < x ∧ x < 2^(w+4))
    (bad : ∀ x ∈ A, ((x : ZMod p)*c)^u = 1) : 2*p.size*A.card < 2^w := by
  let good := fun x : ℕ => x.divisors.card ≤ threshold p.size
  have light := fixed_light (A := A.filter good) hp nz hw hu short
    ⟨fun _ h => small _ (mem_filter.mp h).1,fun _ h => (mem_filter.mp h).2,
      fun _ h => bad _ (mem_filter.mp h).1⟩
  have heavy := rare_heavy (A := A.filter (fun x => ¬ good x)) room
    (fun _ h => small _ (mem_filter.mp h).1) (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
  rw [← card_filter_add_card_filter_not good,mul_add,mul_assoc 2,mul_assoc 2]
  rw [mul_assoc 4] at light heavy
  omega

theorem Alphabet.fixed (ok : Alphabet base) (hp : p.Prime) (nz : c ≠ 0)
    (hw : p.size ≤ 3*w+13 ∧ 2*(w+4) ≤ p.size) (hu : 0 < u)
    (short : u * 2^loss p.size < 2^p.size) (len : ∀ z ∈ D, z.length = w)
    (bad : ∀ z ∈ D, ((base z : ZMod p)*c)^u = 1) :
    2*p.size*D.card < 2^w := by
  rw [← card_image_of_injective D ok.inject]
  refine fixed_count hp nz hw.1 hw.2 hu short ?_ ?_
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    simpa only [len _ hz] using ok.size z
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact bad _ hz

end BitRace.ShortOrder.Triples
