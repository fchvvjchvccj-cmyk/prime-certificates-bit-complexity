import BitRace.Replay.Composite.CountSeries

/-! 接到真实双栈控制表，未命中交给任意后继，原数据、输入后缀和选择带不变。 -/
namespace BitRace.Replay.Composite.CountGap

open Radix Radix.Pre Columns
noncomputable section

variable {V : Type}

def rule (V : Type) : Rule (Phase ⊕ V) (Fintype.card R)
  | .inl s,r => let y := run s r; (.inl y.1,y.2)
  | .inr v,r => (.inr v,r)

def more : Phase ⊕ V → Option (Phase ⊕ V)
  | .inl s => (again s).map Sum.inl
  | .inr _ => none

theorem mapped (V : Type) (s : Phase) (rs : Frame) :
    walk (rule V) (.inl s) rs = (.inl (walk run s rs).1,(walk run s rs).2) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simp only [walk,rule,ih]

theorem mapped_series (V : Type) {s v : Phase} {rs ys : Frame} {k : ℕ}
    (h : Series run again s rs k v ys) :
    Series (rule V) more (.inl s) rs k (.inl v) ys := by
  induction h with
  | @last q rs stop =>
    have hl := Series.last (f := rule V) (again := more) (q := .inl q) (rs := rs)
      (by simp [mapped,more,stop])
    rw [mapped] at hl
    exact hl
  | @next q rs u k v ys go _ ih =>
    exact .next (u := .inl u) (by simp [mapped,more,go]) (by rw [mapped]; exact ih)

abbrev State (V : Type) := PC (Phase ⊕ V) (Fintype.card R)
def entry (V : Type) : State V := Columns.start false (.inl initial)
def port (s : V) : State V := .done (.inr s)

def jump : Cmd V → Cmd (State V)
  | .halt b => .halt b
  | .read j => .read (fun d => port (j d))
  | .toss j => .toss (fun d => port (j d))
  | .putA b q => .putA b (port q)
  | .putB b q => .putB b (port q)
  | .getA j => .getA (fun d => port (j d))
  | .getB j => .getB (fun d => port (j d))

def exit (L : V → Cmd V) (q : V) : Phase ⊕ V → Cmd (State V)
  | .inl s => if reject s then .halt false else jump (L q)
  | .inr s => jump (L s)

def code (L : V → Cmd V) (q : V) := Columns.table (rule V) (resume (rule V) more (exit L q))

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
theorem pass {n k u N : ℕ} (hn : n < 2^N) (hu : u < 2^N) (hk : k < N) (hp : 0 < k)
    (back : ¬ hit n k u → Runs L q x (packet N n (2^k) u) [] t) :
    Runs (code L q) (entry V) x (packet N n (2^k) u) []
      (pad (passes n k u*(36*N+2)) (if hit n k u then .halt false else t)) := by
  have hw : 0 < Fintype.card R := by rw [Pre.width]; decide
  obtain ⟨v,h,hx,hs⟩ := scans hn hu hk hp
  have len : (GapCheck.data N n (2^k) u).length = N := BitRace.Replay.Composite.Affine.rows_len _ _
  rw [show 36*N+2 = 4*Fintype.card R*(GapCheck.data N n (2^k) u).length+2 by rw [len,Pre.width]]
  apply series_runs (exit := exit L q) hw (mapped_series V h)
  by_cases yes : hit n k u
  · rw [ite_eq_left yes]
    exact .halt (by simp [Columns.table,resume,more,hx,exit,hs.mpr yes])
  · rw [ite_eq_right yes]
    exact same_cmd (s' := port q) (by simp [Columns.table,resume,more,hx,exit,port,hs,yes])
      (lifted (q := q) (back yes))

end
end BitRace.Replay.Composite.CountGap
