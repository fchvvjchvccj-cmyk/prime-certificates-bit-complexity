import Init

/-!
# A conditional small-product filter for one local order

Only the plus / plus branch is covered. Both divisibility facts must refer
to the same E and to an actual divisor of n. Neither a large local order
nor the residue tests are assumed to be cheaply obtainable in this file.
-/

namespace BitRace.EF.LocalShape

def shapeDelta (n a b : Nat) : Nat := (b - a) ^ 2 + 4 * (a * b) * n

/-- Each primitive shape has its own modular obstruction. This is not an
assumption about a distribution of primes. -/
def Cleared (n M : Nat) : Prop :=
  ∀ a b : Nat, 0 < a → a ≤ b → Nat.Coprime a b → a * b ≤ M →
    ∃ q : Nat, 1 < q ∧ ∀ t : Nat, t < q → shapeDelta n a b % q ≠ t ^ 2 % q

theorem cofactor {n r s E : Nat} (hn : n = r * s) (hr : 1 < r)
    (hN : E ∣ n - 1) (hR : E ∣ r - 1) : E ∣ s - 1 := by
  have hs : s ≤ r * s := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right s (Nat.le_of_lt hr)
  have d := Nat.dvd_sub hN (Nat.dvd_mul_right_of_dvd hR s)
  rw [hn, Nat.sub_mul, Nat.one_mul] at d
  rwa [show r * s - 1 - (r * s - s) = s - 1 by omega] at d

theorem product_bound {n E M u v : Nat}
    (hn : n = (E * u + 1) * (E * v + 1)) (h : n - 1 < E ^ 2 * (M + 1)) :
    u * v ≤ M := by
  have hprod : E ^ 2 * (u * v) + E * u + E * v + 1 = n := by
    rw [hn, Nat.pow_two, Nat.mul_mul_mul_comm E E u v]
    exact (Nat.succ_mul_succ (E * u) (E * v)).symm
  by_cases hi : u * v ≤ M
  · exact hi
  · have hbad := Nat.mul_le_mul_left (E ^ 2) (show M + 1 ≤ u * v by omega)
    omega

/-- The two factors need not be prime. After removing the common scale,
b times the first factor minus a times the second factor is just b-a. -/
theorem square {n c a b : Nat} (hn : n = (c * a + 1) * (c * b + 1))
    (hab : a ≤ b) : ∃ z : Nat, shapeDelta n a b = z ^ 2 := by
  let X := b * (c * a + 1)
  let Y := a * (c * b + 1)
  have hx : X = c * (a * b) + b := by
    unfold X
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm b c a, Nat.mul_comm b a]
  have hy : Y = c * (a * b) + a := by
    unfold Y
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm a c b]
  have hxy : X - Y = b - a := by omega
  have hp : X * Y = a * b * n := by
    unfold X Y
    rw [Nat.mul_mul_mul_comm b (c * a + 1) a (c * b + 1), Nat.mul_comm b a, hn]
  have hmono : (X - Y) ^ 2 ≤ (X + Y) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_self_le_mul_self (by omega)
  have hsq := Nat.pow_two_sub_pow_two (X + Y) (X - Y)
  rw [show X + Y + (X - Y) = 2 * X by omega,
      show X + Y - (X - Y) = 2 * Y by omega,
      Nat.mul_mul_mul_comm 2 X 2 Y, hp] at hsq
  refine ⟨X + Y, ?_⟩
  unfold shapeDelta
  rw [← hxy, Nat.mul_assoc 4 (a * b) n]
  change (X - Y) ^ 2 + (2 * 2) * (a * b * n) = (X + Y) ^ 2
  rw [← hsq, Nat.add_sub_of_le hmono]

theorem ordered_obstruction {n E M u v : Nat} (hu : 0 < u) (huv : u ≤ v)
    (hn : n = (E * u + 1) * (E * v + 1)) (hb : n - 1 < E ^ 2 * (M + 1)) :
    ¬ Cleared n M := by
  let g := Nat.gcd u v
  let a := u / g
  let b := v / g
  have ha : 0 < a := Nat.div_gcd_pos_of_pos_left v hu
  have hab : a ≤ b := Nat.div_le_div_right huv
  have hcop : Nat.Coprime a b :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left v hu)
  have hm : a * b ≤ M :=
    Nat.le_trans (Nat.mul_le_mul (Nat.div_le_self u g) (Nat.div_le_self v g))
      (product_bound hn hb)
  have hua : g * a = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have hvb : g * b = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have scaled : n = (E * g * a + 1) * (E * g * b + 1) := by
    rw [Nat.mul_assoc E g a, Nat.mul_assoc E g b, hua, hvb, hn]
  obtain ⟨z, hz⟩ := square scaled hab
  intro hClear
  obtain ⟨q, hq, htest⟩ := hClear a b ha hab hcop hm
  apply htest (z % q) (Nat.mod_lt _ (by omega))
  rw [hz]
  exact Nat.pow_mod z 2 q

/-- One genuine local witness excludes the corresponding proper factor.
This is not a primality assertion without a supply of such witnesses. -/
theorem exclude {n r s E M : Nat} (hn : n = r * s) (hr : 1 < r) (hs : 1 < s)
    (hN : E ∣ n - 1) (hR : E ∣ r - 1) (hb : n - 1 < E ^ 2 * (M + 1))
    (hclear : Cleared n M) : False := by
  obtain ⟨v, hv⟩ := cofactor hn hr hN hR
  obtain ⟨u, hu⟩ := hR
  have hu' : 0 < u := by
    by_cases h : u = 0
    · rw [h, Nat.mul_zero] at hu
      omega
    · omega
  have hv' : 0 < v := by
    by_cases h : v = 0
    · rw [h, Nat.mul_zero] at hv
      omega
    · omega
  have hspl : n = (E * u + 1) * (E * v + 1) := by
    rw [← hu, ← hv, Nat.sub_add_cancel (Nat.le_of_lt hr),
      Nat.sub_add_cancel (Nat.le_of_lt hs), hn]
  rcases Nat.le_total u v with h | h
  · exact ordered_obstruction hu' h hspl hb hclear
  · rw [Nat.mul_comm (E * u + 1) (E * v + 1)] at hspl
    exact ordered_obstruction hv' h hspl hb hclear

end BitRace.EF.LocalShape
