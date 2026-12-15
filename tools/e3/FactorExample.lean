import tools.e3.FactorReduced

/-! 上轮素指数样本在 k=1 被截住。另一个样本的最小素因子恰为第一个未检查的候选。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

theorem old_hit : detects LengthGate.exponent := by
  refine ⟨by decide,1,le_rfl,by decide,?_⟩
  rw [show 2*(1*LengthGate.exponent)+1 = LengthGate.modulus by decide]
  exact LengthGate.counter.1

theorem first_hit (ok : Finish LengthGate.exponent j) : j=1 := by
  have a : hit LengthGate.exponent 1=true := by
    rw [hit,decide_eq_true_eq]
    refine ⟨by decide,?_⟩
    rw [show 2*(1*LengthGate.exponent)+1 = LengthGate.modulus by decide]
    exact LengthGate.counter.1
  have := ok.1
  by_contra bad
  rw [ok.2.2.2 1 le_rfl (by omega)] at a
  contradiction

abbrev exponent : ℕ := 147709
abbrev modulus : ℕ := 5908361

theorem exponent_prime : Nat.Prime exponent := by unfold exponent;norm_num

theorem period : 2^exponent ≡ 1 [MOD modulus] := by
  have h := residue_ok 2 modulus 18 exponent (by decide)
  rw [show residue 2 modulus 18 exponent = 1 by decide +kernel] at h
  exact h.symm

def candidate (k : ℕ) := 2*(k*exponent)+1

theorem residues :
    ∀ i : Fin 19, residue 2 (candidate (i.val+1)) 18 exponent ≠ 1 := by
  decide +kernel

theorem not_one {m u : ℕ} (large : 1 < m) (small : u < m)
    (a : u ≡ 1 [MOD m]) : u=1 :=
  a.eq_of_lt_of_lt small large

theorem miss : ¬ refuses exponent := by
  rintro (bad | ⟨_,k,lo,hi,div⟩)
  · exact bad exponent_prime
  rw [show exponent.size=18 by decide] at hi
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

theorem counter : modulus ∣ ones exponent ∧ ¬(ones exponent).Prime ∧
    ¬ rejects (ones exponent) ∧ (ones exponent).Coprime 111546435 := by
  have div := LengthGate.divides_ones period
  refine And.intro div ?_
  constructor
  · intro hp
    have bad := (Nat.dvd_prime hp).mp div
    have large := Nat.lt_size.mp (show 23 < (ones exponent).size by rw [size_ones];decide)
    change 5908361 = 1 ∨ 5908361 = ones exponent at bad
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

end BitRace.Replay.Composite.FactorGate
