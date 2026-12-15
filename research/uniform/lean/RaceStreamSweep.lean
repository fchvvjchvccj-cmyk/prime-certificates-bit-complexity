import RaceStreamDigits

/-! 一趟要求实际从一侧移除至少 b 位，向另一侧写入至少 b 位。
    不限制趟内指令、两栈底部内容或具体方向。 -/
namespace BitRace.PlusTrace.Turn.Stream
open Step Replay Finset

variable {S : Type} {p q s : ℕ} {P : Plan S} {z : Bits}

def transfer (b : ℕ) (u v : Pair) :=
  (v.1.length+b≤u.1.length ∧ u.2.length+b≤v.2.length) ∨
  (v.2.length+b≤u.2.length ∧ u.1.length+b≤v.1.length)

theorem charge {i j : ℕ} (h : i≤j) (m : transfer p.size (track P p z i) (track P p z j)) :
    i+2*p.size ≤ j := by
  have ht := interval P p z i (j-i)
  rw [Nat.add_sub_of_le h] at ht
  obtain ⟨a,b,c,d,x,y,hi,hj,hs⟩ := ht
  simp only [transfer,hi,hj,List.length_append] at m
  omega

structure Sweeps (P : Plan S) (p : ℕ) (z : Bits) (i j : ℕ) where
  count : ℕ
  stamp : ℕ → ℕ
  first : i ≤ stamp 0
  last : stamp count ≤ j
  ordered : Monotone stamp
  moves : ∀ k < count, transfer p.size (track P p z (stamp k)) (track P p z (stamp (k+1)))

theorem Sweeps.bill {i j : ℕ} (H : Sweeps P p z i j) :
    i+H.count*(2*p.size) ≤ j := by
  have h (k : ℕ) (hk : k≤H.count) : i+k*(2*p.size) ≤ H.stamp k := by
    induction k with
    | zero => simpa using H.first
    | succ k ih =>
      have hh := charge (H.ordered (Nat.le_succ k)) (H.moves k hk)
      rw [Nat.succ_mul]
      rw [←add_assoc]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans hh
  exact (h _ le_rfl).trans H.last

/-- 短记录须包含足以恢复两边输出的一切共享信息，包括控制状态、停止位置及跨段进位。 -/
structure Chain (P : Plan S) (p : ℕ) [Fact p.Prime] (s q : ℕ) where
  decoder : Decoder p s q
  cut : Bits → ℕ → ℕ
  last : ∀ z ∈ (P.tree p).good, cut z (blocks p.size) ≤ (P.tree p).time z
  part : ∀ z ∈ (P.tree p).good, ∀ i < blocks p.size,
    ∃ H : Sweeps P p z (cut z i) (cut z (i+1)), H.count≤q →
      ∃ t : Log s q, let x := input p i z
                     x^8=decoder.left i t (lo x)+decoder.right i t (hi x)

def due (b q : ℕ) := blocks b * ((q+1)*(2*b))

variable [Fact p.Prime] (H : Chain P p s q) (budget : s*q≤p.size/12)
include H budget

theorem hard (hg : z ∈ (P.tree p).good)
    (hr : z ∉ rare (H.decoder.library budget) (P.tree p)) :
    due p.size q ≤ (P.tree p).time z := by
  have h (i : ℕ) (hi : i ≤ blocks p.size) : i*((q+1)*(2*p.size)) ≤ H.cut z i := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨m,hm⟩ := H.part z hg i hi
      have ht : q+1 ≤ m.count := by
        by_contra! hh
        obtain ⟨t,he⟩ := hm (by omega)
        exact hr (mem_biUnion.mpr ⟨i,mem_range.mpr hi,
          mem_filter.mpr ⟨hg,H.decoder.exposed budget i t _ he⟩⟩)
      rw [Nat.succ_mul]
      exact (Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_right _ ht)).trans m.bill
  exact (h _ le_rfl).trans (H.last z hg)

theorem paths (hb : 65536≤p.size) (hw : Fold.pick p=p.size-1)
    (spec : Fold.Uniform p (P.tree p)) :
    ∃ A ⊆ (P.tree p).good, 31*(P.tree p).good.card ≤ 32*A.card ∧
      ∀ z ∈ A, due p.size q ≤ (P.tree p).time z :=
  ⟨_,sdiff_subset,majority (H.decoder.library budget) _ hb hw spec,
    fun _ hz => hard H budget (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2⟩

end BitRace.PlusTrace.Turn.Stream
