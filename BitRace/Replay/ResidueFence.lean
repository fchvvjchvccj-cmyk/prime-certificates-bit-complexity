import BitRace.Replay.ResidueCuts

/-! All tests on a sample set are finite. The checker can visit
the listed points and the gaps without computing real roots. -/
namespace BitRace.ClassBox
open Finset Polynomial
variable {P : ℤ[X]} {n F l b i x u v : ℕ} {S : Finset ℕ}

def EmptyGap (S : Finset ℕ) (u v : ℕ) := ∀ z ∈ S, z ≤ u ∨ v ≤ z

def Fence (P : ℤ[X]) (l b : ℕ) (S : Finset ℕ) :=
  S.card ≤ 138 ∧ l ∈ S ∧ b ∈ S ∧ (∀ x ∈ S, l ≤ x ∧ x ≤ b) ∧
  ∀ u ∈ S, ∀ v ∈ S, u+1 < v → EmptyGap S u v →
    Steady P 16 (u+1) (v-1) ∧
      0 < P.eval ((u+1:ℕ):ℤ)*P.eval ((v-1:ℕ):ℤ)

theorem enclose (nz : P ≠ 0) (deg : P.natDegree ≤ 16) (le : l ≤ b) :
    ∃ S, Fence P l b S := by
  let cut := (marks P 16).filter fun z => l ≤ z ∧ z ≤ b
  let S := insert l (insert b cut)
  have within (x) (h : x ∈ S) : l ≤ x ∧ x ≤ b := by
    rcases mem_insert.mp h with rfl|h
    · exact ⟨le_rfl,le⟩
    rcases mem_insert.mp h with rfl|h
    · exact ⟨le,le_rfl⟩
    exact (mem_filter.mp h).2
  have small := (card_filter_le (marks P 16) (fun z => l ≤ z ∧ z ≤ b)).trans (total deg)
  have count : S.card ≤ 138 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right small 1)) 1)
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

theorem Fence.hit (pass : Fence P l b S) (deg : P.natDegree ≤ 16)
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

def Clean (n F : ℕ) (P : ℤ[X]) (S : Finset ℕ) :=
  ∀ x ∈ S, 0 < x → (F*x+1)^2 ≤ n → P.IsRoot (x:ℤ) → ¬ (F*x+1) ∣ n

theorem swept (hp : n.Prime) (pos : 0 < F) (P : ℤ[X]) (S : Finset ℕ) :
    Clean n F P S := by
  intro x _ hx sq _ dv
  have := Nat.mul_pos pos hx
  have e := ((Nat.dvd_prime hp).mp dv).resolve_left (by omega)
  rw [e] at sq
  have := hp.one_lt
  nlinarith

end BitRace.ClassBox
