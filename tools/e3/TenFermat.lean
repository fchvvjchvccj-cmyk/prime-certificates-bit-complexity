import tools.e3.TenLimit
import LucasNine

/-! 全一数的费马检验。用相同缩放值比较第一次平方和位长次平方。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame
open ShapeTest.Power BitRace.EF.Criterion

theorem prime_square {n b : ℕ} (hp : n.Prime) (eq : n+1=2^b) (v : ℕ) :
    v^(2^b) ≡ v^2 [MOD n] := by
  let : Fact n.Prime := ⟨hp⟩
  rw [← eq,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,pow_succ,ZMod.pow_card,sq]

theorem reduce_power {x p j r : ℕ} (hp : p.Prime) (hx : x.Coprime p)
    (lt : r < p-1) (eq : j ≡ r [MOD p-1]) : x^j ≡ x^r [MOD p] := by
  have fh := Nat.ModEq.pow_card_sub_one_eq_one hp hx
  have a := Nat.mod_add_div j (p-1)
  have e : j % (p-1) = r := Eq.trans (show j % (p-1) = r % (p-1) from eq) (Nat.mod_eq_of_lt lt)
  rw [e] at a
  conv_lhs => rw [← a,pow_add,pow_mul]
  simpa only [one_pow,mul_one] using (fh.pow (j/(p-1))).mul_left (x^r)

theorem fails (c : Bool) : ¬ (value c)^(2^exponent) ≡ (value c)^2 [MOD input] := by
  have small : value c ≡ shortValue c [MOD modulus] := by
    have a := LengthGate.scaled_rep (odd_ones exponent_prime.pos) (Marked.base [c]) 16384 163840
      (by rw [size_ones,clock_example.1])
    rw [size_ones,clock_example.1] at a
    exact actual_value c a
  have unit : (shortValue c).Coprime modulus := by cases c <;> decide +kernel
  have period : 2^exponent ≡ 1790366 [MOD modulus-1] := by
    have a := residue_ok 2 (modulus-1) 18 exponent (by decide)
    rw [show residue 2 (modulus-1) 18 exponent=1790366 by decide +kernel] at a
    exact a.symm
  have h := reduce_power sharp.2.1 unit (by decide : 1790366 < modulus-1) period
  have check := residue_ok (shortValue c) modulus 21 1790366 (by decide)
  have ne : ¬ residue (shortValue c) modulus 21 1790366 ≡ (shortValue c)^2 [MOD modulus] := by
    cases c <;> decide +kernel
  intro e
  exact ne (check.trans (h.symm.trans ((small.symm.pow _).trans ((e.of_dvd counter.1).trans (small.pow 2)))))

end BitRace.Replay.Composite.JetGate.TenFrame
