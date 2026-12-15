import BitRace.Replay.RelationSupport
import BitRace.Replay.RelationRules

/-! A bounded family of diagrams with three different vertex indices
in every link. Arbitrary other diagrams remain admissible. -/
namespace BitRace.Relations
open Finset

variable {b : ℕ} {D : Finset ℕ} {t : ℕ}

abbrev Vertex (b : ℕ) (D : Finset ℕ) := ↥(pool b D)
def tasks (b : ℕ) (D : Finset ℕ) := (pool b D).filter (fun t => 3 ≤ t)
abbrev Task (b : ℕ) (D : Finset ℕ) := Option ↥(tasks b D)

def vertex (b : ℕ) (D : Finset ℕ) (t : ℕ) : Vertex b D :=
  if h : t ∈ pool b D then ⟨t,h⟩ else ⟨1,small_mem _ _ (by decide) (by decide)⟩

theorem vertex_val (mem : t ∈ pool b D) : (vertex b D t).val = t := by
  simp [vertex,mem]

def links (b : ℕ) (D : Finset ℕ) : Task b D → Link (Vertex b D)
  | none => ⟨vertex b D 1,vertex b D 4,vertex b D 5⟩
  | some u => ⟨vertex b D (left u.val),vertex b D (right u.val),vertex b D u.val⟩

theorem vertices (b : ℕ) (D : Finset ℕ) :
    Fintype.card (Vertex b D) ≤ 5 + D.card*((b+1)*5) := by
  rw [Fintype.card_coe]
  exact pool_bound _ _

theorem link_count (b : ℕ) (D : Finset ℕ) :
    Fintype.card (Task b D) ≤ 6 + D.card*((b+1)*5) := by
  rw [Fintype.card_option,Fintype.card_coe]
  have h : (tasks b D).card ≤ (pool b D).card := card_filter_le _ _
  have := pool_bound b D
  omega

theorem indices (size : ∀ t ∈ D, t < 2^b) (j : Task b D) :
    let r := links b D j
    r.a.val < r.b.val ∧ r.b.val < r.c.val ∧ r.a.val+r.b.val = r.c.val := by
  cases j with
  | none =>
    simp only [links,vertex_val (small_mem b D (t := 1) (by decide) (by decide)),
      vertex_val (small_mem b D (t := 4) (by decide) (by decide)),
      vertex_val (small_mem b D (t := 5) (by decide) (by decide))]
    decide
  | some v =>
    obtain ⟨hv,le⟩ := mem_filter.mp v.property
    obtain ⟨hl,hr⟩ := closed size hv le
    simp only [links,vertex_val hl,vertex_val hr,vertex_val hv]
    exact (parts le).2

theorem has_step (mem : t ∈ pool b D) (ht : 3 ≤ t) :
    Has (links b D) (vertex b D (left t)) (vertex b D (right t)) (vertex b D t) :=
  ⟨some ⟨t,mem_filter.mpr ⟨mem,ht⟩⟩,rfl⟩

theorem derives_two (b : ℕ) (D : Finset ℕ) :
    Projects (links b D) (vertex b D 1) (vertex b D 2) 2 :=
  diamond (c := vertex b D 3) (d := vertex b D 4) (e := vertex b D 5)
    (has_step (small_mem b D (t := 4) (by decide) (by decide)) (by decide))
    ⟨none,rfl⟩
    (has_step (small_mem b D (t := 5) (by decide) (by decide)) (by decide))

theorem derives (size : ∀ t ∈ D, t < 2^b) (mem : t ∈ pool b D) (pos : 0 < t) :
    Projects (links b D) (vertex b D 1) (vertex b D t) t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases small : t < 3
    · interval_cases t
      · exact self _ _
      · exact derives_two b D
    have le := le_of_not_gt small
    obtain ⟨p,l,h,eq⟩ := parts le
    obtain ⟨a,c⟩ := closed size mem le
    have step := append (ih (left t) (by omega) a p) (ih (right t) h c (by omega))
      (has_step mem le)
    rwa [eq] at step

end BitRace.Relations
