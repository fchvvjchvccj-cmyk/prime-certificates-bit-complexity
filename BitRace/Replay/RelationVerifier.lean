import BitRace.Replay.RelationGraph
import BitRace.EF.Criterion.Density

/-! A concrete verifier for a bounded diagram. Besides scalar bounds
it checks units, local products, one terminal and nontrivial projections.
The order and its distinct prime factors are not free inputs. -/
namespace BitRace.Relations
open Finset

def request (F : ℕ) := insert F (F.primeFactors.image fun r => F/r)
abbrev Node (F : ℕ) := Vertex F.size (request F)
abbrev Diagram (F : ℕ) := Node F → ℕ
def key (F : ℕ) := vertex F.size (request F)
def network (F : ℕ) := links F.size (request F)

theorem request_bound (F : ℕ) : (request F).card ≤ F.size+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (EF.Criterion.factor_count (Nat.lt_size_self F))) _)

theorem request_size (F : ℕ) (t : ℕ) (h : t ∈ request F) : t < 2^F.size := by
  refine lt_of_le_of_lt ?_ (Nat.lt_size_self F)
  rcases mem_insert.mp h with eq|mem
  · exact eq.le
  · obtain ⟨_,_,rfl⟩ := mem_image.mp mem
    exact Nat.div_le_self _ _

theorem budget (F : ℕ) :
    Fintype.card (Node F) ≤ 5+5*(F.size+1)^2 ∧
    Fintype.card (Task F.size (request F)) ≤ 6+5*(F.size+1)^2 := by
  have bound : (request F).card*((F.size+1)*5) ≤ 5*(F.size+1)^2 := by
    exact (Nat.mul_le_mul_right _ (request_bound F)).trans_eq (by ring)
  exact ⟨(vertices _ _).trans (Nat.add_le_add_left bound _),
    (link_count _ _).trans (Nat.add_le_add_left bound _)⟩

variable {n F p : ℕ}

theorem main_mem (F : ℕ) : F ∈ pool F.size (request F) :=
  target_mem _ (mem_insert_self _ _)

theorem sub_mem {r : ℕ} (h : r ∈ F.primeFactors) : F/r ∈ pool F.size (request F) :=
  target_mem _ (mem_insert_of_mem (mem_image.mpr ⟨r,h,rfl⟩))

def verify (n F : ℕ) (x : Diagram F) : Bool :=
  decide (1 < n ∧ 0 < F ∧ F < n ∧ n < (F+1)^2 ∧
    (∀ i, x i < n ∧ (x i).Coprime n) ∧
    (∀ s, x (network F s).a * x (network F s).b ≡ x (network F s).c [MOD n]) ∧
    x (key F F) = 1 ∧
    ∀ r ∈ F.primeFactors, 0 < x (key F (F/r)) ∧ n.Coprime (x (key F (F/r))-1))

theorem verified {x : Diagram F} (yes : verify n F x = true) : n.Prime := by
  obtain ⟨hn,pos,_,size,units,rows,last,each⟩ := of_decide_eq_true yes
  refine square (i := key F 1) (x := x) (E := network F) hn size
    ⟨pos,⟨fun i => (units i).2,rows⟩,⟨key F F,last,derives (request_size F) (main_mem F) pos⟩,?_⟩
  intro r hr
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
  exact ⟨_,each r hr,derives (request_size F) (sub_mem hr)
    (Nat.div_pos (Nat.le_of_dvd pos dv) pr.pos)⟩

end BitRace.Relations
