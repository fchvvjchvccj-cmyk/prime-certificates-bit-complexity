import BitRace.Replay.LightProducts
import BitRace.Replay.FactorTen

/-! 三个短字的整数积可以长于模数。按精确阶分组，不要求在机器中分解 p−1。
    先删去少数约数过多的字，再计同阶碰撞。允许任意公共非零缩放。 -/

namespace BitRace.ShortOrder.Triples

open Finset

variable {p H T B Q D w L M : ℕ} {A : Finset ℕ} {c : ZMod p}

theorem groups (hp : p.Prime) (nz : c ≠ 0) (small : ∀ x ∈ A, 0 < x ∧ x < H)
    (tax : ∀ x ∈ A, x.divisors.card ≤ B) (lt : H ≤ p)
    (bad : ∀ x ∈ A, orderOf ((x : ZMod p)*c) ≤ T) (fit : H^3 ≤ Q*p) :
    A.card^3 ≤ B^5*(Q*T)*(p-1).divisors.card^3 := by
  let : Fact p.Prime := ⟨hp⟩
  let f (x : ℕ) := orderOf ((x : ZMod p)*c)
  let V := (p-1).divisors
  let members (d : ℕ) := A.filter fun x => f x = d
  have zero : p-1 ≠ 0 := by have := hp.two_le; omega
  have occurs (x : ℕ) (hx : x ∈ A) : f x ∈ V := by
    obtain ⟨pos,hi⟩ := small x hx
    have cast : (x : ZMod p) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt pos (hi.trans_le lt) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    exact Nat.mem_divisors.mpr
      ⟨orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (mul_ne_zero cast nz)),zero⟩
  have one : 1 ∈ V := Nat.mem_divisors.mpr ⟨one_dvd _,zero⟩
  obtain ⟨d,hd,eq⟩ := exists_mem_eq_sup V ⟨1,one⟩ (fun j => (members j).card)
  have bound : A.card ≤ (members d).card * V.card := by
    apply card_le_mul_card_image_of_maps_to (f := f) occurs
    intro j hj
    rw [← eq]
    exact Finset.le_sup (f := fun j => (members j).card) hj
  have cap : (members d).card^3 ≤ B^5*(Q*T) := by
    by_cases ne : (members d).Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨mem,de⟩ := mem_filter.mp hx
      have high : d ≤ T := de ▸ bad x mem
      have g : Light p d H B c (members d) := by
        refine ⟨fun i hi => small _ (mem_filter.mp hi).1,fun i hi => tax _ (mem_filter.mp hi).1,?_⟩
        intro i hi
        rw [← (mem_filter.mp hi).2]
        exact pow_orderOf_eq_one _
      exact (g.cube hp (Nat.pos_of_mem_divisors hd) nz fit).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ high))
    · rw [not_nonempty_iff_eq_empty.mp ne];simp
  exact (Nat.pow_le_pow_left bound 3).trans (by rw [mul_pow];exact Nat.mul_le_mul_right _ cap)

def expense (b D : ℕ) := 3*(2+b.size)+5*(5+2*b.size)+D

/-- 当三倍字长低于 b 时，整数积无需商。统一用自然数减法截断。 -/
def trade (b w D L M : ℕ) :=
  (expense b D + (3*(w+4)+1-b))*L + (M+b)*3 < w*(3*L)

theorem few (hp : p.Prime) (nz : c ≠ 0) (room : 2*(w+4) ≤ p.size)
    (tax : ∀ x ∈ A, x.divisors.card ≤ threshold p.size)
    (small : ∀ x ∈ A, 0 < x ∧ x < 2^(w+4))
    (bad : ∀ x ∈ A, orderOf ((x : ZMod p)*c) ≤ 2^D)
    (tau : (p-1).divisors.card^L ≤ 2^(M+p.size)) (save : trade p.size w D L M) :
    4*p.size*A.card < 2^w := by
  let j := 3*(w+4)+1-p.size
  have low : 2^(p.size-1) ≤ p := Nat.lt_size.mp (by omega)
  have fit : (2^(w+4))^3 ≤ 2^j*p := by
    apply le_trans _ (Nat.mul_le_mul_left _ low)
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold j;omega)
  have lt : 2^(w+4) ≤ p := (Nat.pow_le_pow_right (by decide) (by omega)).trans low
  have card := groups hp nz small tax lt bad fit
  have scale : 4*p.size ≤ 2^(2+p.size.size) := by
    rw [pow_add];exact Nat.mul_le_mul_left _ (Nat.lt_size_self _).le
  have first : (4*p.size*A.card)^3 ≤ 2^(expense p.size D+j)*(p-1).divisors.card^3 := by
    rw [mul_pow]
    apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left scale _) card)
    unfold threshold expense
    rw [← mul_assoc,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    apply le_of_eq
    ring_nf
  have last : (4*p.size*A.card)^(3*L) < (2^w)^(3*L) := by
    rw [pow_mul]
    apply lt_of_le_of_lt (Nat.pow_le_pow_left first L)
    rw [mul_pow, pow_right_comm (p-1).divisors.card]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tau 3))
    rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) save
  exact lt_of_not_ge fun h => last.not_ge (Nat.pow_le_pow_left h _)

theorem count (hp : p.Prime) (nz : c ≠ 0) (room : 2*(w+4) ≤ p.size)
    (small : ∀ x ∈ A, 0 < x ∧ x < 2^(w+4))
    (bad : ∀ x ∈ A, orderOf ((x : ZMod p)*c) ≤ 2^D)
    (tau : (p-1).divisors.card^L ≤ 2^(M+p.size)) (save : trade p.size w D L M) :
    2*p.size*A.card < 2^w := by
  let good := fun x : ℕ => x.divisors.card ≤ threshold p.size
  have light := few (A := A.filter good) hp nz room (fun _ h => (mem_filter.mp h).2)
    (fun _ h => small _ (mem_filter.mp h).1) (fun _ h => bad _ (mem_filter.mp h).1) tau save
  have heavy := rare_heavy (A := A.filter (fun x => ¬ good x)) room
    (fun _ h => small _ (mem_filter.mp h).1) (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
  rw [← card_filter_add_card_filter_not good,mul_add]
  rw [mul_assoc 4] at light heavy
  rw [mul_assoc 2,mul_assoc 2]
  omega

end BitRace.ShortOrder.Triples
