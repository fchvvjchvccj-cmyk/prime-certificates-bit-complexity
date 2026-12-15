import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.RootTest
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.FastRow
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Program

namespace UniformPair.Flow

open Finset

variable {I : Type} {B : I → ℕ} {G : I → Store} {n : I → ℕ}

theorem trial (a : Bin B G n) :
    ∃ b, Bit B G b ∧ ∀ i, b i = true ↔
      ∀ m ∈ Icc 2 (limit (n i).size), m ∣ n i → m = n i := by
  let P := fun i j => j+2 ∣ n i → j+2 = n i
  have test := every ((unary_limit a).sub (Unary.const 1)) P (by
    intro J e H k ext _ u
    have m := u.bin.add (Bin.const 2)
    have x := ext.bin a
    refine ⟨_, (((x.mod m).zero).and (m.equal x).not).not, fun j => ?_⟩
    simp [P, Nat.dvd_iff_mod_eq_zero, imp_iff_not_or])
  obtain ⟨b,hb,h⟩ := test
  refine ⟨b,hb,fun i => ?_⟩
  rw [h]
  constructor
  · intro all m hm
    obtain ⟨l,r⟩ := mem_Icc.mp hm
    have hh := all (m-2) (by omega)
    unfold P at hh
    rwa [Nat.sub_add_cancel l] at hh
  · exact fun all j hj => all _ (mem_Icc.mpr ⟨by omega, by omega⟩)

theorem powers (a : Bin B G n) :
    ∃ b, Bit B G b ∧ ∀ i, b i = true ↔ NotPower (n i) := by
  let P := fun i j => Nat.nthRoot (j+2) (n i) ^ (j+2) ≠ n i
  have test := every (a.len.sub (Unary.const 1)) P (by
    intro J e H k ext _ u
    have m := u.add (Unary.const 2)
    have x := ext.bin a
    have root := binRoot x m (fun _ => by omega)
    refine ⟨_, ((root.pow m).equal x).not, fun j => ?_⟩
    simp [P])
  obtain ⟨b,hb,h⟩ := test
  refine ⟨b,hb,fun i => ?_⟩
  rw [h]
  constructor
  · intro all m hm
    obtain ⟨l,r⟩ := mem_Icc.mp hm
    have hh := all (m-2) (by omega)
    unfold P at hh
    rwa [Nat.sub_add_cancel l] at hh
  · exact fun all j hj => all _ (mem_Icc.mpr ⟨by omega, by omega⟩)

theorem rows (a : Bin B G n) (lo : ∀ i, 2 ≤ n i) :
    Bit B G (fun i => rowTest (n i)) := by
  let P := fun i k => ∀ j < k+1, Congruence (n i) (k+1) j
  have test := every (unary_limit a) P (by
    intro J e H k ext _ u
    have r := u.add (Unary.const 1)
    apply every r (fun i j => Congruence (n (e i)) (k i + 1) j)
    intro K g L j lift' _ v
    refine ⟨_, binCheck (lift'.bin (ext.bin a)) (lift'.un r) v.bin
      (fun z => lo _) (by intro z; omega), ?_⟩
    intro z
    rw [packedCheck_eq (lo _) (Nat.succ_pos _), check_spec (lo _) (Nat.succ_pos _)])
  obtain ⟨b,hb,h⟩ := test
  apply hb.eqv
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [h, rowTest_spec (lo i)]
  constructor
  · intro all m hm
    obtain ⟨l,r⟩ := mem_Icc.mp hm
    have hh := all (m-1) (by omega)
    unfold P at hh
    rwa [Nat.sub_add_cancel l] at hh
  · exact fun all j hj => all _ (mem_Icc.mpr ⟨by omega, by omega⟩)

theorem larger (a : Bin B G n) (lo : ∀ i, 2 ≤ n i) : Bit B G (fun i => primeFlag (n i)) := by
  obtain ⟨b,hb,t⟩ := trial a
  obtain ⟨c,hc,u⟩ := powers a
  apply (hb.and (hc.and (rows a lo))).eqv
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, t, u, rowTest_spec (lo i), primeFlag, decide_eq_true_eq,
    ← test_iff, Test, lo i, true_and]

theorem prime (a : Bin B G n) : Bit B G (fun i => primeFlag (n i)) := by
  have ge := (Bin.const 2).le a
  have fixed := ge.choose a (Bin.const 2)
  have good := larger fixed (by
    intro i
    split
    · rename_i h
      exact of_decide_eq_true h
    · exact le_rfl)
  apply (ge.and good).eqv
  intro i
  by_cases h : 2 ≤ n i
  · simp [h]
  · have bad : ¬(n i).Prime := fun hp => h hp.two_le
    simp [h, bad, primeFlag]

theorem uniform : Target := by
  have input : Bin Nat.size (fun n : ℕ => [n.bits.reverse]) id := by
    have h : Can Nat.size (fun n : ℕ => [n.bits.reverse]) (fun n => n.bits.reverse) :=
      Can.var ((Bound.base Nat.size).mono (by intro i; simp [bitlen]))
    exact h.rev.eq (by simp)
  exact sufficient (Many.polynomial (Can.realize primeFlag (prime input)))

end UniformPair.Flow
