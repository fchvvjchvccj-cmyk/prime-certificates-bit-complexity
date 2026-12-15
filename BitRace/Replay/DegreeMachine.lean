import BitRace.Replay.DegreeProduct
import BitRace.Replay.DegreeBalance

/-! Padded, canonical digits of a partial factor. One physical
cyclic multiply returns all coefficients of its ordinary product.
Checking residues, obtaining both inputs and loading them into
the work strip remain separate obligations. -/
namespace BitRace.PowerClass.Degree
open Finset Polynomial Replay EF.Criterion.Sweep Shift.Packed Shift.Cyclic

noncomputable def digits {n : ℕ} (h : ℕ) (P : (ZMod n)[X]) (i : ZMod h) := (P.coeff i.val).val
def width (h n : ℕ) := 2*n.size+h.size+1

theorem room (h n : ℕ) : h*n^2+1 < 2^width h n := by
  have step := Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self h)
    (Nat.pow_le_pow_left (Nat.lt_size_self n).le 2) (by positivity)
  have strict : h*n^2 < 2^(2*n.size+h.size) := by
    rw [pow_add,mul_comm 2 n.size,pow_mul,mul_comm _ (2^h.size)]
    exact step
  rw [width,pow_succ 2 (2*n.size+h.size)]
  have pos : 1 < 2^(2*n.size+h.size) ∨ 2*n.size+h.size=0 := by
    by_cases e : 2*n.size+h.size=0
    · exact Or.inr e
    exact Or.inl (one_lt_pow₀ (by decide : 1<(2:ℕ)) e)
  omega

variable {h n K N w : ℕ} [NeZero n]

theorem decode [NeZero h] (P : (ZMod n)[X]) (lo : P.natDegree < h) :
    pol (fun i => (digits h P i:ZMod n)) = P := by
  simp only [digits,ZMod.natCast_zmod_val]
  exact readback _ lo

theorem by_product [Fact h.Prime] [Nontrivial (ZMod n)]
    {P Q : (ZMod n)[X]} (low : P.natDegree+Q.natDegree < h) :
    P*Q=cyclotomic h (ZMod n) ↔
      ∀ i, cyc (digits h P) (digits h Q) i ≡ 1 [MOD n] := by
  have px := decode P (by omega : P.natDegree < h)
  have qx := decode Q (by omega : Q.natDegree < h)
  have step := equal (n:=n) (digits h P) (digits h Q) (by rwa [px,qx])
  rwa [px,qx] at step

theorem issue [NeZero h] {S : Type} {code : S → Cmd S} {s : S} {u a b : Bits} {tree : Tree}
    (e : Cell K ≃ Column (span K)) (hk : 0 < K) (len : 2 ≤ N)
    (align : w*h=K*N) (wide : width h n ≤ w)
    (P Q : (ZMod n)[X])
    (next : Runs code s u (stack (strip e N (pack (2^w) (digits h P))
      (pack (2^w) (digits h Q)) (pack (2^w) (cyc (digits h P) (digits h Q))) 1) a) b tree) :
    Runs (Output.program e code s) (Output.beginAt K) u
      (stack (strip e N (pack (2^w) (digits h P)) (pack (2^w) (digits h Q)) 0 1) a) b
      (timed (Output.charge K N) tree) :=
  Output.convolve e hk len align _ _ (fun _ => (ZMod.val_lt _).le)
    (fun _ => (ZMod.val_lt _).le)
    ((room h n).trans_le (Nat.pow_le_pow_right (by decide) wide)) next

end BitRace.PowerClass.Degree
