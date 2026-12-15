import BitRace.AtomRace

/-! An elementary expansion argument for any graph on the actual
labels. Edges are indexed by distinct integers, parallel edges
are allowed, and a label need not use the whole input width. -/
namespace BitRace.ShortSeeds.Atoms.Thin
open Finset

variable {I : Type} [DecidableEq I] {S : Finset ℕ} {V : Finset I}

structure Ends (I : Type) where
  L : ℕ → I
  R : ℕ → I

namespace Ends
variable (e : Ends I)

def Inside (A : Finset ℕ) (V : Finset I) := ∀ t ∈ A, e.L t ∈ V ∧ e.R t ∈ V

def star (A : Finset ℕ) (v : I) := A.filter fun t => e.L t = v ∨ e.R t = v
def touch (A : Finset ℕ) (V : Finset I) := A.filter fun t => e.L t ∈ V ∨ e.R t ∈ V
def inner (A : Finset ℕ) (V : Finset I) := A.filter fun t => e.L t ∈ V ∧ e.R t ∈ V

def Thick (A : Finset ℕ) (V : Finset I) :=
  V.Nonempty ∧ e.Inside A V ∧ ∀ v ∈ V, 3 ≤ (e.star A v).card

theorem prune (cover : e.Inside S V) (many : 2*V.card < S.card) :
    ∃ A ⊆ S, ∃ W ⊆ V, e.Thick A W := by
  induction V using Finset.strongInductionOn generalizing S with
  | _ V ih =>
    by_cases good : ∀ v ∈ V, 3 ≤ (e.star S v).card
    · have ne : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨a,ha⟩ := ne
      exact ⟨S,Subset.rfl,V,Subset.rfl,⟨_,(cover a ha).1⟩,cover,good⟩
    push Not at good
    obtain ⟨v,hv,small⟩ := good
    let A := S \ e.star S v
    have sub : A ⊆ S := sdiff_subset
    have rest : e.Inside A (V.erase v) := by
      intro t h
      obtain ⟨mem,no⟩ := mem_sdiff.mp h
      obtain ⟨left,right⟩ := cover t mem
      exact ⟨mem_erase.mpr ⟨fun eq => no (mem_filter.mpr ⟨mem,Or.inl eq⟩),left⟩,
        mem_erase.mpr ⟨fun eq => no (mem_filter.mpr ⟨mem,Or.inr eq⟩),right⟩⟩
    have hi : 2*(V.erase v).card < A.card := by
      unfold A
      rw [card_erase_of_mem hv,card_sdiff_of_subset (show e.star S v ⊆ S from filter_subset _ _)]
      have := card_pos.mpr (show V.Nonempty from ⟨_,hv⟩)
      omega
    obtain ⟨B,b,W,w,h⟩ := ih (V.erase v) (erase_ssubset hv) rest hi
    exact ⟨B,b.trans sub,W,w.trans (erase_subset _ _),h⟩

theorem edges (enough : ∀ v ∈ V, 3 ≤ (e.star S v).card) :
    3*V.card ≤ (e.touch S V).card + (e.inner S V).card := by
  calc
    _ = ∑ _v ∈ V, 3 := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ v ∈ V, (e.star S v).card := sum_le_sum enough
    _ ≤ (∑ v ∈ V, ∑ t ∈ S, ((if e.L t = v then 1 else 0)+(if e.R t = v then 1 else 0))) := by
      apply sum_le_sum
      intro v _
      rw [star,card_filter]
      apply sum_le_sum
      intro t _
      split_ifs <;> simp_all
    _ = _ := by
      rw [sum_comm,touch,inner,card_filter,card_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]
      by_cases a : e.L t ∈ V <;> by_cases b : e.R t ∈ V <;> simp [a,b]

end Ends
end BitRace.ShortSeeds.Atoms.Thin



/-! For a path of length at most t, the numerator and denominator
are at most H^t. Every edge not used by the path remains coprime. -/
namespace BitRace.ShortSeeds.Atoms.Thin
open Finset

variable {I : Type} {S U : Finset ℕ} {x : I → ℕ} {H n t : ℕ} {r v w : I}

def Rep (n H : ℕ) (S U : Finset ℕ) (x : I → ℕ) (r v : I) (t : ℕ) :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≤ H^t ∧ b ≤ H^t ∧
    x v*a ≡ x r*b [MOD n] ∧
    ∀ j ∈ S, j ∉ U → j.Coprime a ∧ j.Coprime b

theorem root (n H : ℕ) (S : Finset ℕ) (x : I → ℕ) (r : I) : Rep n H S ∅ x r r 0 :=
  ⟨1,1,by decide,by decide,by simp,by simp,Nat.ModEq.refl _,by simp⟩

theorem fresh {j : ℕ} (h : Suitable S H) (mem : j ∈ S) (new : j ∉ U)
    (pos : 0 < H) (room : H^(2*t+1) < n) (unit : (x r).Coprime n)
    (p : Rep n H S U x r v t) (q : Rep n H S U x r w t)
    (link : x v ≡ j*x w [MOD n]) : False := by
  obtain ⟨a,b,ap,bp,al,bl,u,ua⟩ := p
  obtain ⟨c,d,cp,dp,cl,dl,z,za⟩ := q
  have same : x r*(b*c) ≡ x r*(a*(j*d)) [MOD n] := by
    calc
      _ = (x r*b)*c := (mul_assoc _ _ _).symm
      _ ≡ (x v*a)*c [MOD n] := u.symm.mul_right c
      _ ≡ (j*x w*a)*c [MOD n] := (link.mul_right _).mul_right _
      _ = a*(j*(x w*c)) := by ring
      _ ≡ a*(j*(x r*d)) [MOD n] := (z.mul_left j).mul_left a
      _ = _ := by ring
  have equal := Nat.ModEq.cancel_left_of_coprime unit.symm.gcd_eq_one same
  have big : H^t*H^t*H < n := by
    rwa [← pow_add,← pow_succ,← two_mul]
  have lt : b*c < n := lt_of_le_of_lt ((Nat.mul_le_mul bl cl).trans
    (Nat.le_mul_of_pos_right _ pos)) big
  have high : a*(j*d) < n := by
    rw [show a*(j*d)=a*d*j by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al dl) (h.1 _ mem).2) big
  have eq := equal.eq_of_lt_of_lt lt high
  have dvd : j ∣ b*c := by rw [eq];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have cop := (ua j mem new).2.mul_right (za j mem new).1
  apply (h.1 _ mem).1.ne'
  simpa only [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] using cop.of_dvd_right dvd

end BitRace.ShortSeeds.Atoms.Thin
