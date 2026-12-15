import RaceFoldBill

/-! 只累计实际到达的工序。费用必须来自整条重放路径，包含停止检查与输出。 -/
namespace BitRace.PlusTrace.Fold
open Replay Finset
open Solo (scale)

variable {t : Tree} {p : ℕ}

def visited (t : Tree) (stop : Bits → ℕ) (i : ℕ) :=
  t.leaves.filter fun z => i<stop z

def spent (t : Tree) (stop : Bits → ℕ) (fee : ℕ → Bits → ℕ) (N : ℕ) :=
  ∑ i ∈ range N, ∑ z ∈ visited t stop i, fee i z

theorem account {stop : Bits → ℕ} {N : ℕ} (cap : ∀ z ∈ t.leaves, stop z ≤ N)
    (fee : ℕ → Bits → ℕ) : spent t stop fee N =
      ∑ z ∈ t.leaves, ∑ i ∈ range (stop z), fee i z := by
  unfold spent visited
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [←sum_filter]
  have he : (range N).filter (fun i => i<stop z) = range (stop z) := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp (fun h => h.trans_le (cap z hz))
  rw [he]

theorem byStage [Fact p.Prime] (hb : 36≤p.size) (spec : Uniform p t)
    {stop : Bits → ℕ} {N : ℕ} (cap : ∀ z ∈ t.leaves, stop z ≤ N)
    (fee : ℕ → Bits → ℕ)
    (bill : ∀ z ∈ t.leaves, t.cost z ≤ ∑ i ∈ range (stop z), fee i z)
    (limit : scale p*spent t stop fee N < CM.U p.size*((scale p-1)*2^pick p)) :
    t.Pays p.size := by
  have hf := spec.losses hb
  have hcard := card_sdiff_add_card_eq_card (show t.good ⊆ t.leaves from filter_subset _ _)
  rw [spec.card] at hcard
  have ht : (scale p-1)*2^pick p ≤ scale p*t.good.card := by
    rw [←hcard,mul_add,Nat.sub_mul (scale p) 1 t.good.card,one_mul]
    have hs : 1 ≤ scale p := by unfold scale;omega
    have he := Nat.mul_le_mul_right t.good.card hs
    rw [one_mul] at he
    omega
  apply (spec.cancel _).mpr
  apply Nat.lt_of_mul_lt_mul_left (a:=scale p)
  have he : (∑ z ∈ t.leaves, t.cost z) ≤ spent t stop fee N := by
    rw [account cap];exact sum_le_sum bill
  apply (Nat.mul_le_mul_left _ he).trans_lt
  apply limit.trans_le
  rw [mul_left_comm (scale p)]
  exact Nat.mul_le_mul_left _ ht

theorem latest (t : Tree) {stop : Bits → ℕ} (fee : ℕ → Bits → ℕ)
    (bill : ∀ z ∈ t.leaves, t.time z + 1 ≤ ∑ i ∈ range (stop z), fee i z)
    (limit : ∀ z ∈ t.leaves, (∑ i ∈ range (stop z), fee i z) < CM.V p)
    (c : Bits) : t.time c+1 < CM.V p := by
  obtain ⟨z,hz,ht⟩ := Tree.dominated t c
  exact (Nat.succ_le_succ ht).trans_lt ((bill z hz).trans_lt (limit z hz))

end BitRace.PlusTrace.Fold
