import BitRace.Replay.TripleClasses

/-! 沿用短字，允许共同非零缩放，同时覆盖给定位数内的全部余因子。 -/
namespace BitRace.ShortOrder.Triples
open Finset

def Room (b j k C : ℕ) := k*(44+13*b.size+top b j) + 3*(C+b) < k*b

variable {p b j k C : ℕ} {c : ZMod p} {A : Finset ℕ}

private def lossBits (b j : ℕ) :=
  3*(2+b.size) + 5*(5+2*b.size) + quotient b + top b j

private theorem exponent (room : Room b j k C) :
    lossBits b j*k + (C+b)*3 < WordScan.width b*(3*k) := by
  have eq : lossBits b j+b = 3*WordScan.width b+(44+13*b.size+top b j) := by
    unfold lossBits quotient WordScan.width
    omega
  unfold Room at room
  nlinarith only [room,congrArg (fun x => x*k) eq]

theorem light_rate (hp : p.Prime) (hb : 2048 ≤ p.size) (hc : c ≠ 0)
    (small : ∀ x ∈ A, 0 < x ∧ x < 2^(WordScan.width p.size+4))
    (lt : ∀ x ∈ A, x.divisors.card ≤ threshold p.size)
    (bad : ∀ x ∈ A, orderOf ((x : ZMod p)*c) ≤ 2^top p.size j)
    (divs : (p-1).divisors.card^k ≤ 2^(C+p.size))
    (room : Room p.size j k C) : 4*p.size*A.card < 2^WordScan.width p.size := by
  have count := light_classes hp hb hc small lt bad
  have bit : 4*p.size ≤ 2^(2+p.size.size) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.lt_size_self _).le
  have step : (4*p.size*A.card)^3 ≤ 2^lossBits p.size j * (p-1).divisors.card^3 := by
    rw [mul_pow]
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left bit 3) count).trans_eq ?_
    unfold threshold lossBits
    rw [← pow_mul,← pow_mul,show (2+p.size.size)*3 = 3*(2+p.size.size) by omega,
      show (5+2*p.size.size)*5 = 5*(5+2*p.size.size) by omega]
    simp only [pow_add]
    ring
  have high : (4*p.size*A.card)^(3*k) < (2^WordScan.width p.size)^(3*k) := by
    rw [pow_mul]
    calc
      _ ≤ (2^lossBits p.size j * (p-1).divisors.card^3)^k := Nat.pow_le_pow_left step k
      _ ≤ 2^(lossBits p.size j*k) * (2^(C+p.size))^3 := by
        rw [mul_pow, ← pow_mul, pow_right_comm (p-1).divisors.card]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left divs 3)
      _ < _ := by
        rw [← pow_mul,← pow_add,← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (exponent room)
  exact lt_of_not_ge fun h => high.not_ge (Nat.pow_le_pow_left h _)

theorem all_rate (hp : p.Prime) (hb : 2048 ≤ p.size) (hc : c ≠ 0)
    (small : ∀ x ∈ A, 0 < x ∧ x < 2^(WordScan.width p.size+4))
    (bad : ∀ x ∈ A, orderOf ((x : ZMod p)*c) ≤ 2^top p.size j)
    (divs : (p-1).divisors.card^k ≤ 2^(C+p.size))
    (room : Room p.size j k C) : 2*p.size*A.card < 2^WordScan.width p.size := by
  let light (x : ℕ) := x.divisors.card ≤ threshold p.size
  let L := A.filter light
  let H := A.filter fun x => ¬ light x
  have a := light_rate hp hb hc (A := L)
    (fun x h => small x (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
    (fun x h => bad x (mem_filter.mp h).1) divs room
  have b := rare_heavy (w := WordScan.width p.size) (b := p.size) (A := H)
    (by unfold WordScan.width;omega) (fun x h => small x (mem_filter.mp h).1)
    (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
  have eq : L.card + H.card = A.card := card_filter_add_card_filter_not light
  rw [← eq,mul_add]
  nlinarith only [a,b]

theorem scaled_words (hp : p.Prime) (hb : 2048 ≤ p.size) (hc : c ≠ 0)
    (divs : (p-1).divisors.card^k ≤ 2^(C+p.size)) (room : Room p.size j k C)
    {D : Finset Bits} (len : ∀ z ∈ D, z.length = WordScan.width p.size)
    (bad : ∀ z ∈ D, orderOf ((Marked.base z : ZMod p)*c) ≤ 2^top p.size j) :
    2*p.size*D.card < 2^WordScan.width p.size := by
  rw [← card_image_of_injective D Marked.injective]
  apply all_rate hp hb hc _ _ divs room
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,hi⟩ := Marked.interval z
    rw [len z hz] at hi
    exact ⟨lt_of_lt_of_le (by positivity) lo,hi⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact bad z hz

end BitRace.ShortOrder.Triples
