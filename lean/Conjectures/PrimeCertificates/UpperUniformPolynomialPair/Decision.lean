import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.RootTest
import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.FastRow
import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Program
import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Pair

namespace UniformPair.Flow

open Finset

variable {I : Type} {B : I → ℕ} {G : I → Store} {n : I → ℕ}

theorem trial (a : Bin B G n) (r : Unary B G (fun i => Single.select (n i))) :
    ∃ b, Bit B G b ∧ ∀ i, b i = true ↔
      ∀ m, 2 ≤ m → m ≤ Single.select (n i) → m ∣ n i → m = n i := by
  let P := fun i j => j+2 ∣ n i → j+2 = n i
  have test := every (r.sub (Unary.const 1)) P (by
    intro J e H k ext _ u
    have m := u.bin.add (Bin.const 2)
    have x := ext.bin a
    refine ⟨_, (((x.mod m).zero).and (m.equal x).not).not, fun j => ?_⟩
    simp [P, Nat.dvd_iff_mod_eq_zero, imp_iff_not_or])
  obtain ⟨b,hb,h⟩ := test
  refine ⟨b,hb,fun i => ?_⟩
  rw [h]
  constructor
  · intro all m l hi
    have hh := all (m-2) (by omega)
    unfold P at hh
    rwa [Nat.sub_add_cancel l] at hh
  · exact fun all j hj => all _ (by omega) (by omega)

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

theorem rows (a : Bin B G n) (lo : ∀ i, 2 ≤ n i)
    (r : Unary B G (fun i => Single.select (n i))) :
    ∃ b, Bit B G b ∧ ∀ i, b i = true ↔ Single.Rows (n i) (Single.select (n i)) := by
  let P := fun i k => Congruence (n i) (Single.select (n i)) (k+1)
  have test := every ((a.len.mul (unarySqrt r)).sub (Unary.const 1)) P (by
    intro J e H k ext _ u
    have pos (j : J) := Single.select_gt_one (lo (e j))
    refine ⟨_, binCheck (ext.bin a) (ext.un r) u.bin.succ (fun j => lo _) pos, ?_⟩
    intro j
    have hr : 0 < Single.select (n (e j)) := Nat.zero_lt_of_lt (pos j)
    rw [packedCheck_eq (lo _) hr, check_spec (lo _) hr])
  obtain ⟨b,hb,h⟩ := test
  refine ⟨b,hb,fun i => ?_⟩
  rw [h,Single.Rows]
  constructor
  · intro all m hm hu
    have row := all (m-1) (by omega)
    unfold P at row
    rwa [Nat.sub_add_cancel hm] at row
  · exact fun all j hj => all _ (by omega) (by omega)

theorem decideWith (a : Bin B G n) (lo : ∀ i, 2 ≤ n i)
    (r : Unary B G (fun i => Single.select (n i))) :
    Bit B G (fun i => primeFlag (n i)) := by
  obtain ⟨b,hb,t⟩ := trial a r
  obtain ⟨c,hc,u⟩ := powers a
  obtain ⟨d,hd,v⟩ := rows a lo r
  apply (hb.and (hc.and hd)).eqv
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,t,u,v,primeFlag,decide_eq_true_eq,
    ← Single.test_iff,Single.Test,lo i,true_and]

/-- 一次迭代把选模结果留在栈上，使试除和所有平移检查读取同一个模数。 -/
theorem larger (a : Bin B G n) (lo : ∀ i, 2 ≤ n i) :
    Bit B G (fun i => primeFlag (n i)) := by
  let F := fun i k => if k = (0 : ℕ) then flag (primeFlag (n i)) else marks (Single.select (n i))
  have r := unarySelect a
  have init : Can B G (fun i => F i 1) := r
  have go := down (F := F) (Unary.const 1) init (r.small.add (Bound.const 1)) (by
    intro i k _
    unfold F
    split
    · have le : (flag (primeFlag (n i))).length ≤ 1 := by cases primeFlag (n i) <;> decide
      omega
    · exact Nat.le_succ _) (by
      intro J e H k ext lt _ old
      have cached : Unary (fun j => B (e j)) H (fun j => Single.select (n (e j))) :=
        old.eq (by intro j; simp [F])
      apply (decideWith (ext.bin a) (fun j => lo _) cached).eq
      intro j
      simp [F,show k j = 0 by have := lt j; omega])
  exact go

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
