import BitRace.Replay.Composite.GapCheck

/-! 一次九轨往返。三台小自动机只读对应的位，命中拒绝，未中恢复原包。 -/
namespace BitRace.Replay.Composite.GapCheck

open Radix Radix.Pre Columns BitRace.Replay.Composite.Affine
noncomputable section

abbrev Q := Mode × Mode × Mode
def init : Q := (start,start,start)
def done : Mode → Bool
  | .top => true
  | _ => false

def result (s : Q) : Bool := done s.1 && done s.2.1 && !done s.2.2

def ok (s : Q) (n f u : ℕ) :=
  valid s.1 n u ∧ valid s.2.1 f 0 ∧ ¬ valid s.2.2 u 0

def changeState (s : Q) (d : R → Bool) : Q :=
  (advance s.1 (d none) (d (some .u)),
   advance s.2.1 (d (some .f)) false,
   advance s.2.2 (d (some .u)) false)

theorem done_spec (s : Mode) : done s = true ↔ valid s 0 0 := by
  cases s <;> simp [done,valid,eq_comm (a := (0:ℕ)) (b := 2^_)]

theorem change_ok (s : Q) (n f u : ℕ) :
    ok (changeState s (fun i => bit (save n (input f u) i))) (n/2) (f/2) (u/2) ↔
      ok s n f u := by
  have h (v : ℕ) : bit v = digit v := by
    simp [bit,digit]
    omega
  unfold ok
  rw [step s.1 n u,step s.2.1 f 0,step s.2.2 u 0]
  simp only [changeState,save,input,frame,h]
  rfl

variable {n f u N : ℕ} {V : Type}

def rule (V : Type) : Rule (Q ⊕ V) (Fintype.card R) := fun s r =>
  (s.map (fun q => changeState q ((book R).symm r)) id,r)

def data (N n f u : ℕ) := rows N (save n (input f u))

theorem walk_ok (V : Type) (s : Q) (hn : n < 2^N) (hf : f < 2^N) (hu : u < 2^N) :
    ∃ a : Q, walk (rule V) (.inl s) (data N n f u) = (.inl a,data N n f u) ∧
      (result a = true ↔ ok s n f u) := by
  induction N generalizing s n f u with
  | zero =>
    rw [pow_zero] at hn hf hu
    refine ⟨s,rfl,?_⟩
    rw [show n = 0 by omega,show f = 0 by omega,show u = 0 by omega]
    simp only [result,ok,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,done_spec,and_assoc]
  | succ N ih =>
    rw [pow_succ] at hn hf hu
    let d := fun i => bit (save n (input f u) i)
    have eq : data (N+1) n f u = book R d :: data N (n/2) (f/2) (u/2) := by
      have e : (fun i => save n (input f u) i / 2) = save (n/2) (input (f/2) (u/2)) := by
        funext i
        rcases i with _|i
        · simp [save]
        cases i <;> simp [save,input,frame]
      rw [data,rows,e]
      rfl
    obtain ⟨a,h₁,h₂⟩ := ih (n := n/2) (f := f/2) (u := u/2) (changeState s d)
      (by omega) (by omega) (by omega)
    refine ⟨a,?_,h₂.trans (change_ok s n f u)⟩
    rw [eq,walk]
    have h : rule V (.inl s) (book R d) = (.inl (changeState s d),book R d) := by
      simp [rule]
    rw [h]
    simp only [h₁]

abbrev State (V : Type) := PC (Q ⊕ V) (Fintype.card R)
def entry (V : Type) : State V := Columns.start false (.inl init)
def port (s : V) : State V := .done (.inr s)

def jump : Cmd V → Cmd (State V)
  | .halt b => .halt b
  | .read j => .read (fun d => port (j d))
  | .toss j => .toss (fun d => port (j d))
  | .putA b q => .putA b (port q)
  | .putB b q => .putB b (port q)
  | .getA j => .getA (fun d => port (j d))
  | .getB j => .getB (fun d => port (j d))

def exit (L : V → Cmd V) (q : V) : Q ⊕ V → Cmd (State V)
  | .inl s => if result s then .halt false else jump (L q)
  | .inr s => jump (L s)

def code (L : V → Cmd V) (q : V) := Columns.table (rule V) (exit L q)

variable {L : V → Cmd V} {q : V} {x a b : Bits} {t : Tree}

theorem lifted {s : V} (h : Runs L s x a b t) : Runs (code L q) (port s) x a b t := by
  have eq (r : V) : code L q (port r) = jump (L r) := rfl
  induction h with
  | halt h => exact .halt (by rw [eq,h]; rfl)
  | read h _ ih => exact .read (by rw [eq,h]; rfl) ih
  | toss h _ _ ih il => exact .toss (by rw [eq,h]; rfl) ih il
  | putA h _ ih => exact .putA (by rw [eq,h]; rfl) ih
  | getA h _ ih => exact .getA (by rw [eq,h]; rfl) ih
  | putB h _ ih => exact .putB (by rw [eq,h]; rfl) ih
  | getB h _ ih => exact .getB (by rw [eq,h]; rfl) ih

open Classical in
theorem pass (hn : n < 2^N) (hf : f < 2^N) (hu : u < 2^N)
    (back : ¬ Hit n f u → Runs L q x (packet N n f u) [] t) :
    Runs (code L q) (entry V) x (packet N n f u) []
      (pad (36*N+2) (if Hit n f u then .halt false else t)) := by
  have hw : 0 < Fintype.card R := by rw [Pre.width]; decide
  obtain ⟨s,h,hs⟩ := walk_ok V init hn hf hu
  change result s = true ↔ Hit n f u at hs
  have len : (data N n f u).length = N := rows_len _ _
  rw [show 36*N+2 = 4*Fintype.card R*(data N n f u).length+2 by rw [len,Pre.width]]
  apply roundtrip (f := rule V) (exit := exit L q) (q := .inl init) hw (data N n f u)
  rw [h]
  by_cases yes : Hit n f u
  · rw [ite_eq_left yes]
    exact .halt (by simp [Columns.table,exit,hs.mpr yes])
  · rw [ite_eq_right yes]
    exact same_cmd (s' := port q) (by simp [Columns.table,exit,port,hs,yes]) (lifted (q := q) (back yes))

end
end BitRace.Replay.Composite.GapCheck
