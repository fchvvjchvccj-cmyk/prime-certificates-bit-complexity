import tools.e3.ShapeRuns

/-! 整数带读入时复算第一轮摘要，无需构造第一轮的输出列。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

def watch (q : Cursor) (b : Bool) := (pulse q b true).1
def early (q : Cursor) := (assess origin q).2
def preview (n : ℕ) := early (n.bits.tail.foldl watch start)

theorem fold_eq (q : Cursor) (w : Bits) :
    w.foldl watch q = (walk action q (cells w)).1 := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih => exact ih (watch q x)

theorem shortcut (gs : List ℕ) :
    preview (raw gs) = (rule origin (seedRows gs)).2 := by
  rw [preview,fold_eq]
  change early (walk action start (feed (raw gs))).1 = _
  rw [← (rows_eq gs).1]
  unfold start
  rw [traverse,zero_add]
  rfl

theorem slow_iff (g : ℕ) (gs : List ℕ) :
    preview (raw (g::gs)) = none ↔
      (∀ a ∈ gs, a%Rad=g%Rad) ∧ (∃ a ∈ g::gs, Rad ≤ a) := by
  rw [shortcut,rule,(rows_eq _).2.2.1]
  have hd := header g gs
  rw [← hd.2.1,← hd.2.2]
  simp only [assess,vote]
  cases (collect fresh (g::gs)).ok <;> cases (collect fresh (g::gs)).more <;> simp

def Ready (n : ℕ) (y : Bool) (j : ℕ) : Prop :=
  (j=0 ∧ preview n = some y) ∨
  (2 ≤ j ∧ preview n = none ∧
    ∀ {S : Type} (go : Bool → S) (L : S → Cmd S) (u v : Bits) (tree : Tree),
      Runs L (go y) u n.bits.reverse v tree →
      Runs (attach go L) (.inl .init) u n.bits.reverse v (timed (Stride.bill n.size j) tree))

theorem profile (hn : Odd n) (big : 1 < n) :
    ∃ y j, (y = true ↔ hit n) ∧ j ≤ rounds n.size ∧ Ready n y j := by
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
      rw [Stride.tape,e,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append]
      omega
    rw [eq] at sm
    simp [data,row,feed,Nat.size_eq_bits_len] at sm
    have hi : (raw gs).size < 2^((raw gs).size.size) := Nat.lt_size_self _
    apply (show a < (raw gs).size from by omega).trans
    rw [show Rad = 2^8 from rfl,← pow_mul]
    exact hi.trans_le (Nat.pow_le_pow_right (by decide) (by unfold d;omega))
  obtain ⟨y,j,p,_,hi,iff⟩ := find_path d _ origin nz room
  rw [ls,ms,← exact_iff] at iff
  have proof : Ready (raw gs) y j ∨ (preview (raw gs) = some y) := by
    have slow : 2 ≤ j → preview (raw gs) = none → Ready (raw gs) y j := by
      intro lo stop
      refine .inr ⟨lo,stop,?_⟩
      intro S go L u v tr run
      have ready := attached go p (raw gs).bits.tail (u:=u) (v:=v) (tree:=tr) (L:=L) eq
      rw [len,← first] at ready
      exact ready run
    cases p with
    | stop h => exact .inr ((shortcut gs).trans h)
    | next h tail =>
      have pos : ∀ {f xs y j}, TracePath f xs y j → 0 < j := by
        intro f xs y j u;cases u <;> omega
      have := pos tail
      exact .inl (slow (by omega) ((shortcut gs).trans h))
  rcases proof with s|s
  · exact ⟨y,j,iff,hi,s⟩
  · exact ⟨y,0,iff,Nat.zero_le _,.inl ⟨rfl,s⟩⟩

end BitRace.Replay.Composite.ShapeTest
