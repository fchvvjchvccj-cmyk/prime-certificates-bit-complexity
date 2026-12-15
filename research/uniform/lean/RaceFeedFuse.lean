import RaceFeedReturn

/-! 将逐列预处理与蒙哥马利第一趟去程融合。中间四轨列表仅出现在证明中。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)

open LucasMove (Cursor price)

variable {K m N n x y : ℕ} {Q S : Type} (e : Full K)

abbrev Pre (Q : Type) (m K : ℕ) := Q → Column m → Q × Hardware.Col K

def combine (f : Pre Q m K) (s : Q × Core K) (c : Column m) :=
  let v := f s.1 c
  let z := rule e false s.2 v.2
  ((v.1,z.1),z.2)

theorem compose (f : Pre Q m K) (q : Q) (s : Core K) (l : List (Column m)) :
    pass (combine e f) (q,s) l =
    let v := pass f q l
    let z := walk (rule e false) s v.2
    ((v.1,z.1),z.2) := by
  induction l generalizing q s with
  | nil => rfl
  | cons c l ih => simp only [pass,combine,ih,walk]

abbrev Gate (Q : Type) (m K : ℕ) := Cursor (Q × Core K) m (MulDigit.width K)
abbrev Addr (Q : Type) (m K : ℕ) (S : Type) := Gate Q m K ⊕ (Narrow.Slot K ⊕ S)

def wire (exit : Bool → S) : Narrow.Slot K → Addr Q m K S
  | .done (q,s) => if q.mark then .inr (.inr (exit (Hardware.accept s)))
                   else .inr (.inl (Narrow.initial K))
  | p => .inr (.inl p)

def turn (s : Q × Core K) : Addr Q m K S := .inr (.inl (.enter true s.2))
def entry (q : Q) : Addr Q m K S := .inl (.begin (q,start K))

variable (f : Pre Q m K) (exit : Bool → S) (next : S → Cmd (Addr Q m K S))

def program : Addr Q m K S → Cmd (Addr Q m K S)
  | .inl p => code false (combine e f) Sum.inl turn p
  | .inr (.inl p) => command (rule e) (wire exit) p
  | .inr (.inr t) => next t

theorem wired : Wired (program e f exit next) e (wire exit) (fun v => .inr (.inr (exit v))) := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro p hp
  cases p with
  | done q => exact (hp q rfl).elim
  | _ => rfl

def bill (m K N : ℕ) := price m (MulDigit.width K) N + leftCost K N

variable {a b u : Bits} {tree : Replay.Tree}

theorem fused (q : Q) (l : List (Column m)) (len : l.length=N)
    (pre : (pass f q l).2=rows e N x y n 0 1)
    (hN : 0<N) (ho : Odd n) (hR : 4*n≤(2^K)^N) (hx : x<2*n) (hy : y<2*n)
    (r : ∀ z : ℕ, z<2*n → Runs (program e f exit next) (.inr (.inr (exit (Narrow.hit n x y))))
      u (stack (rows e N 0 y n z 0) a) b tree) :
    Runs (program e f exit next) (entry q) u (stack l a) b (timed (bill m K N) tree) := by
  have s := back (wired e f exit next) hN ho hR hx hy r
  have h : ∀ p, program e f exit next (.inl p)=code false (combine e f) Sum.inl turn p :=
    fun _ => rfl
  rw [bill,timed_add,←len]
  apply move (a:=a) (b:=b) (u:=u) h (q,start K) l
  simp only [compose,pre,len]
  exact s

end BitRace.OrbitEnd.Feed
