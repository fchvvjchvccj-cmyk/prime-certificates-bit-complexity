import BitRace.ClassRace

/-! The sample bound here depends on the actual degree, so the
quadratic and each cubic only require five and eight points. -/
namespace BitRace.DigitClass
open Finset Polynomial ClassBox
variable {P : ℤ[X]} {n F l b d x u v : ℕ} {S : Finset ℕ}

def samples (d : ℕ) := (∑ i ∈ range (d+1), (d-i)) + 2

theorem marks_bound (deg : P.natDegree ≤ d) :
    (marks P d).card ≤ ∑ i ∈ range (d+1), (d-i) := by
  refine card_biUnion_le.trans ?_
  apply sum_le_sum
  intro i hi
  exact (few _).trans (descends deg (by have := mem_range.mp hi;omega))

def Band (P : ℤ[X]) (d l b : ℕ) (S : Finset ℕ) :=
  S.card ≤ samples d ∧ l ∈ S ∧ b ∈ S ∧ (∀ x ∈ S, l ≤ x ∧ x ≤ b) ∧
  ∀ u ∈ S, ∀ v ∈ S, u+1 < v → EmptyGap S u v →
    Steady P d (u+1) (v-1) ∧
      0 < P.eval ((u+1:ℕ):ℤ)*P.eval ((v-1:ℕ):ℤ)

theorem compact (nz : P ≠ 0) (deg : P.natDegree ≤ d) (le : l ≤ b) :
    ∃ S, Band P d l b S := by
  let cut := (marks P d).filter fun z => l ≤ z ∧ z ≤ b
  let S := insert l (insert b cut)
  have within (x) (h : x ∈ S) : l ≤ x ∧ x ≤ b := by
    rcases mem_insert.mp h with rfl|h
    · exact ⟨le_rfl,le⟩
    rcases mem_insert.mp h with rfl|h
    · exact ⟨le,le_rfl⟩
    exact (mem_filter.mp h).2
  have small := (card_filter_le (marks P d) (fun z => l ≤ z ∧ z ≤ b)).trans (marks_bound deg)
  have count : S.card ≤ samples d := by
    have c : cut.card ≤ ∑ i ∈ range (d+1), (d-i) := small
    have t := card_insert_le b cut
    have m := card_insert_le l (insert b cut)
    unfold S samples
    omega
  refine ⟨S,count,mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),within,?_⟩
  intro u hu v hv gap free
  apply on_gap nz (by omega)
  intro x hx lo hi
  have a := within u hu
  have c := within v hv
  have mem : x ∈ S :=
    mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hx,by omega⟩))
  have := free x mem
  omega

theorem Band.hit (pass : Band P d l b S) (deg : P.natDegree ≤ d)
    (lo : l ≤ x) (hi : x ≤ b) (root : P.IsRoot (x:ℤ)) : x ∈ S := by
  obtain ⟨_,left,right,_,gap⟩ := pass
  by_contra miss
  obtain ⟨u,hu,largest⟩ := exists_max_image (S.filter (· ≤ x)) id
    ⟨l,mem_filter.mpr ⟨left,lo⟩⟩
  obtain ⟨v,hv,least⟩ := exists_min_image (S.filter (x ≤ ·)) id
    ⟨b,mem_filter.mpr ⟨right,hi⟩⟩
  obtain ⟨a,u_le⟩ := mem_filter.mp hu
  obtain ⟨c,v_le⟩ := mem_filter.mp hv
  have lt : u < x := lt_of_le_of_ne u_le (by rintro rfl;contradiction)
  have gt : x < v := lt_of_le_of_ne v_le (by rintro rfl;contradiction)
  have open' : EmptyGap S u v := by
    intro z hz
    rcases le_total z x with h|h
    · exact Or.inl (largest z (mem_filter.mpr ⟨hz,h⟩))
    · exact Or.inr (least z (mem_filter.mpr ⟨hz,h⟩))
  obtain ⟨stable,strong⟩ := gap u a v c (by omega) open'
  exact stable.out deg strong (by omega : u+1 ≤ x) (by omega) root

theorem counts : samples 2 = 5 ∧ samples 3 = 8 := by decide +kernel

end BitRace.DigitClass
