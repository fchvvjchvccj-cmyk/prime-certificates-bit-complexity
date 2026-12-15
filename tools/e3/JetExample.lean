import tools.e3.JetReduced

/-! 用内核逐一检查 166 个连续指标。首个可能遗漏的素因子恰好出现。 -/
namespace BitRace.Replay.Composite.JetGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open DuoGate (left right mode gap rows row_length stack_length xval yval saved count_eq countTime prepared Load loader pair hit low locate)
open LengthGate (lo digit Sign order higher)
open FactorGate (rem rem_bound rem_step bitTest spin Spin digitStep total sub small lo_iff lo_zero split_spin)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

abbrev exponent : ℕ := 149197
abbrev modulus : ℕ := 49831799

theorem exponent_prime : Nat.Prime exponent := by unfold exponent;norm_num

theorem period : 2^exponent ≡ 1 [MOD modulus] := by
  have h := residue_ok 2 modulus 18 exponent (by decide)
  rw [show residue 2 modulus 18 exponent = 1 by decide +kernel] at h
  exact h.symm

def candidate (k : ℕ) := 2*(k*exponent)+1

set_option maxHeartbeats 1600000 in
theorem residues :
    ∀ i : Fin 166, residue 2 (candidate (i.val+1)) 18 exponent ≠ 1 := by
  decide +kernel

theorem not_one {m u : ℕ} (large : 1 < m) (small : u < m)
    (a : u ≡ 1 [MOD m]) : u=1 :=
  a.eq_of_lt_of_lt small large

theorem none_before (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 166) :
    ¬ candidate k ∣ ones exponent := by
  intro div
  let m := candidate k
  have large : 1 < m := by unfold m candidate exponent;omega
  have h := residue_ok 2 m 18 exponent (by decide)
  have eq : residue 2 m 18 exponent = 1 := by
    apply not_one large
    · rw [residue]
      exact Nat.mod_lt _ (by omega)
    · exact h.trans ((period_ones exponent).of_dvd div)
  have no := residues ⟨k-1,by omega⟩
  simp only [Nat.sub_add_cancel lo] at no
  exact no eq

theorem miss : ¬ refuses exponent := by
  rintro (bad | ⟨_,k,lo,hi,div⟩)
  · exact bad exponent_prime
  rw [show rounds exponent=41 by decide] at hi
  rcases div with x|y
  · have eq : left exponent (k*exponent) = (4*k-1)*exponent := by
      rw [left,show gap (mode exponent)=1 by decide,Nat.sub_mul,mul_assoc]
    rw [eq] at x
    exact none_before (4*k-1) (by omega) (by omega) x
  · rw [right,← mul_assoc 4 k exponent] at y
    exact none_before (4*k) (by omega) (by omega) y

theorem counter : modulus ∣ ones exponent ∧ ¬(ones exponent).Prime ∧
    ¬ rejects (ones exponent) ∧ (ones exponent).Coprime 111546435 := by
  have div := LengthGate.divides_ones period
  refine And.intro div ?_
  constructor
  · intro hp
    have bad := (Nat.dvd_prime hp).mp div
    have large := Nat.lt_size.mp (show 26 < (ones exponent).size by rw [size_ones];decide)
    change 49831799 = 1 ∨ 49831799 = ones exponent at bad
    omega
  constructor
  · exact mt (hit_ones exponent).mp miss
  · apply clean_small (by decide) _ wheel_bound
    intro x hx le
    exact (exponent_prime.coprime_iff_not_dvd.mpr
      (fun h => (by decide : ¬exponent ≤ 102) ((Nat.le_of_dvd hx h).trans le))).symm

theorem sharp : floor exponent = modulus ∧ modulus.Prime ∧
    ∀ p, Nat.Prime p → p ∣ ones exponent → modulus ≤ p := by
  have e : floor exponent=modulus := by decide
  have low (p : ℕ) (hp : p.Prime) (dv : p ∣ ones exponent) : modulus ≤ p :=
    e ▸ prime_floor (by decide : 8 ≤ exponent) miss hp dv
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (by decide : modulus ≠ 1)
  have eq := le_antisymm (Nat.le_of_dvd (by decide : 0 < modulus) dv)
    (low p hp (dv.trans counter.1))
  exact ⟨e,eq ▸ hp,low⟩

end BitRace.Replay.Composite.JetGate
