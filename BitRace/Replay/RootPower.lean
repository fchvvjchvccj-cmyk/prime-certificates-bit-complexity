import BitRace.Replay.TripleSpare

/-! 固定幂核的一次抽样。用平衡乘积和逐层约数计数处理任意短正整数，
    无需抽素数、在机上计算约数个数或假定解析数论猜想。 -/

namespace BitRace.ShortOrder.Triples
open Finset
open scoped Pointwise

variable {p b d H B Q w h r : ℕ} {A : Finset ℕ} {c : ZMod p}


theorem Light.doubling (a : Light p d H B c A) (hp : p.Prime) (hd : 0<d)
    (nz : c ≠ 0) (fit : H^(2^h) ≤ Q*p) :
    A.card^(2^h) ≤ B^(h*2^h)*(Q*d) := by
  let : Fact p.Prime := ⟨hp⟩
  induction h generalizing H B A c with
  | zero =>
    simp only [pow_zero,pow_one,zero_mul,one_mul] at fit ⊢
    exact a.residues hp hd nz fit
  | succ h ih =>
    have eq (u : ℕ) : u^(2^(h+1)) = (u*u)^(2^h) := by
      rw [pow_succ',pow_mul,sq]
    rw [eq] at fit ⊢
    have step := ih (a.mul a) (mul_ne_zero nz nz) fit
    calc
      _ ≤ (B*B*(A*A).card)^(2^h) := Nat.pow_le_pow_left (a.growth a) _
      _ = (B*B)^(2^h) * (A*A).card^(2^h) := mul_pow _ _ _
      _ ≤ (B*B)^(2^h) * ((B*B)^(h*2^h)*(Q*d)) := Nat.mul_le_mul_left _ step
      _ = _ := by
        rw [← mul_assoc,← pow_add,← sq,← pow_mul]
        congr 2
        ring

def toll (b h r : ℕ) := 2+b.size+r+(r+(5+2*b.size))*h

theorem light_root (hp : p.Prime) (hd : 0<d) (nz : c ≠ 0)
    (low : ∀ x ∈ A, x.divisors.card ≤ 2^r*threshold p.size)
    (small : ∀ x ∈ A, 0 < x ∧ x < 2^(w+4))
    (bad : ∀ x ∈ A, ((x : ZMod p)*c)^d = 1)
    (fit : (w+4)*2^h < p.size)
    (save : toll p.size h r * 2^h + d.size ≤ w*2^h) :
    4*p.size*2^r*A.card < 2^w := by
  let : Fact p.Prime := ⟨hp⟩
  have obj : Light p d (2^(w+4)) (2^r*threshold p.size) c A := ⟨small,low,bad⟩
  have cut : (2^(w+4))^(2^h) ≤ 1*p := by rw [one_mul,← pow_mul]; exact Nat.lt_size.mp fit
  have grow := obj.doubling hp hd nz cut
  rw [one_mul] at grow
  have gain : (4*p.size*2^r*A.card)^(2^h) < (2^w)^(2^h) := by
    rw [mul_pow]
    apply lt_of_le_of_lt (Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
        (Nat.lt_size_self p.size).le)) _) grow)
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self d) (by unfold threshold;positivity))
      (by positivity))
    rw [threshold,show (4:ℕ) = 2^2 from rfl,← pow_add,← pow_add,← pow_mul,
      ← pow_add,← pow_mul,← pow_add,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold toll at save
    convert save using 1
    ring
  exact lt_of_not_ge fun h => gain.not_ge (Nat.pow_le_pow_left h _)

end BitRace.ShortOrder.Triples
