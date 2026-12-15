import tools.e3.StrideReturn

/-! 从完整逆序整数到完整逆序整数。总费用含制备、实际扫描、清标记和复原。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

def rounds (b : ℕ) := (b.size-1)/8+1

theorem budget (hb : 131072 ≤ b) (le : j ≤ rounds b) :
    2048*bill b j ≤ b^2 := by
  have size := Nat.lt_size.mpr (show 2^17 ≤ b by omega)
  have lo := Nat.lt_size.mp (by omega : b.size-1 < b.size)
  have bound := (scale (by omega : 17 ≤ b.size-1)).1
  unfold rounds at le
  have high : 2048*(8+12*j) ≤ b := by omega
  have a : cost 2 (b-1) ≤ 12*b := by unfold Sweep.cost;omega
  have cap : bill b j ≤ (8+12*j)*b := by
    unfold bill
    have := Nat.mul_le_mul_left j a
    rw [add_mul,mul_comm 12 j,mul_assoc j]
    omega
  rw [sq]
  exact (Nat.mul_le_mul_left _ cap).trans (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ high)

theorem large_samples :
    rounds 131072 = 3 ∧ bill 131072 1 = 2621429 ∧ bill 131072 3 = 5767141 := by
  decide

theorem measured (hn : Odd n) (big : 1 < n) :
    ∃ y j, (y = true ↔ detects n) ∧ 0 < j ∧ j ≤ rounds n.size ∧
      ∀ {S : Type} (go : Bool → S) (L : S → Cmd S) (u v : Bits) (tree : Tree),
        Runs L (go y) u n.bits.reverse v tree →
        Runs (wrap go L) (.inl .init) u n.bits.reverse v (timed (bill n.size j) tree) := by
  obtain ⟨gs,rfl⟩ := parse hn
  obtain ⟨eq,_,ls,ms⟩ := rows_eq gs
  have nz : seedRows gs ≠ [] := by
    cases gs with
    | nil => exact (big.ne rfl).elim
    | cons => simp [seedRows]
  have first : (raw gs).bits = true :: (raw gs).bits.tail := by rw [(binary gs).2];rfl
  have len : (raw gs).bits.tail.length+1 = (raw gs).size := by
    exact (congrArg List.length first.symm).trans (Nat.size_eq_bits_len _)
  let d := ((raw gs).size.size-1)/8
  have room (a : ℕ) (ha : a ∈ lens (seedRows gs)) : a < Rad^(d+1) := by
    rw [ls] at ha
    let row : Row := (List.replicate a true,true)
    have mem : row ∈ seedRows gs := List.mem_map.mpr ⟨a,ha,rfl⟩
    have sm : (data row).length ≤ (tape (seedRows gs)).length := by
      obtain ⟨l,r,e⟩ := List.append_of_mem mem
      rw [tape,e,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append]
      omega
    rw [eq] at sm
    simp [data,row,feed,Nat.size_eq_bits_len] at sm
    have hi : (raw gs).size < 2^((raw gs).size.size) := Nat.lt_size_self _
    apply (show a < (raw gs).size from by omega).trans
    rw [show Rad = 2^8 from rfl,← pow_mul]
    exact hi.trans_le (Nat.pow_le_pow_right (by decide) (by unfold d;omega))
  obtain ⟨y,j,p,lo,hi,iff⟩ := path_exists d _ false nz room
  rw [ls,ms,exact_test] at iff
  refine ⟨y,j,iff,lo,hi,?_⟩
  intro S go L u v tr run
  have ready := wrapped go p (raw gs).bits.tail (u:=u) (v:=v) (tree:=tr) (L:=L) eq
  rw [len,← first] at ready
  exact ready run

theorem within (hn : Odd n) (big : 131072 ≤ n.size) (go : Bool → S)
    (r : ∀ y, (y = true ↔ detects n) → Runs L (go y) u n.bits.reverse v tree) :
    ∃ j, 0 < j ∧ j ≤ rounds n.size ∧ 2048*bill n.size j ≤ n.size^2 ∧
      Runs (wrap go L) (.inl .init) u n.bits.reverse v (timed (bill n.size j) tree) := by
  have gt := Nat.lt_size.mp (by omega : 1 < n.size)
  obtain ⟨y,j,eq,pos,le,run⟩ := measured hn (by omega)
  exact ⟨j,pos,le,budget big le,run go L u v tree (r y eq)⟩

end BitRace.Replay.Composite.Stride
