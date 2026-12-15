import BitRace.Replay.StretchThreshold

/-! Gap-coded monic factors. A word is the low binary payload with
an implicit high one. The word delimiters are part of the traffic.
One fixed finite control works for every degree, number of nonzero
slots and coefficient width. No random-access operations are assumed. -/
namespace BitRace.PowerClass.Stretch.Sparse

def nat : Bits → ℕ
  | [] => 1
  | x::xs => 2*nat xs + if x then 1 else 0

def word : Bits → Bits
  | [] => [false]
  | x::xs => true::x::word xs

theorem nat_pos (xs : Bits) : 0 < nat xs := by
  induction xs with
  | nil => exact Nat.one_pos
  | cons x xs ih => rw [nat];omega

theorem word_size (xs : Bits) : (word xs).length = 2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [word,List.length_cons];omega

inductive Tape where
  | top (gap : Bits)
  | more (gap val : Bits) (tail : Tape)

def packet : Tape → Bits
  | .top g => false::word g
  | .more g v r => true::(word g ++ word v ++ packet r)

def charge : Tape → ℕ
  | .top g => 2*g.length+2
  | .more g v r => 2*g.length+2*v.length+3+charge r

theorem packet_size (p : Tape) : (packet p).length = charge p := by
  induction p with
  | top g => rw [packet,charge,List.length_cons,word_size]
  | more g v r ih =>
    simp only [packet,charge,List.length_cons,List.length_append,word_size,ih]
    omega

inductive Dest where
  | terminal | coefficient | next
  deriving DecidableEq

instance : Fintype Dest where
  elems := {.terminal,.coefficient,.next}
  complete d := by cases d <;> simp

inductive Parser where
  | row
  | size (d : Dest)
  | bit (d : Dest)
  | ok | bad
  deriving DecidableEq, Fintype

def after : Dest → Parser
  | .terminal => .ok
  | .coefficient => .size .next
  | .next => .row

def step : Parser → Bool → Parser
  | .row, false => .size .terminal
  | .row, true => .size .coefficient
  | .size d, false => after d
  | .size d, true => .bit d
  | .bit d, _ => .size d
  | .ok, _ => .bad
  | .bad, _ => .bad

def scan : Parser → Bits → Parser
  | q, [] => q
  | q, x::xs => scan (step q x) xs

theorem consume (d : Dest) (g rest : Bits) :
    scan (.size d) (word g ++ rest) = scan (after d) rest := by
  induction g with
  | nil => rfl
  | cons x xs ih => exact ih

theorem complete (p : Tape) : scan .row (packet p) = .ok := by
  induction p with
  | top g =>
    change scan (.size .terminal) (word g) = .ok
    simpa only [List.append_nil,after,scan] using consume .terminal g []
  | more g v r ih =>
    rw [packet,List.append_assoc,scan,step,consume,after,consume,after]
    exact ih

theorem parseWord {d : Dest} {w : Bits} (hit : scan (.size d) w = .ok) :
    ∃ g rest : Bits, w=word g ++ rest ∧ scan (after d) rest = .ok := by
  cases w with
  | nil => contradiction
  | cons b bs =>
    cases b with
    | false => exact ⟨[],bs,rfl,hit⟩
    | true =>
      cases bs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨g,r,e,h⟩ := parseWord (w:=xs) (d:=d) hit
        exact ⟨x::g,r,by rw [e];rfl,h⟩
termination_by w.length

theorem bad (w : Bits) : scan .bad w = .bad := by
  induction w with
  | nil => rfl
  | cons b bs ih => exact ih

theorem must_end {w : Bits} (hit : scan .ok w = .ok) : w=[] := by
  cases w with
  | nil => rfl
  | cons x xs => rw [scan,step,bad] at hit;contradiction

theorem sound {w : Bits} (hit : scan .row w = .ok) : ∃ p, w=packet p := by
  cases w with
  | nil => contradiction
  | cons b bs =>
    cases b with
    | false =>
      obtain ⟨g,r,e,h⟩ := parseWord (w:=bs) (d:=.terminal) hit
      exact ⟨.top g,by rw [e,must_end h,List.append_nil];rfl⟩
    | true =>
      obtain ⟨g,r,e,h⟩ := parseWord (w:=bs) (d:=.coefficient) hit
      obtain ⟨v,q,t,j⟩ := parseWord (w:=r) (d:=.next) h
      have len : q.length < (true::bs).length := by
        rw [e,t,List.length_cons,List.length_append,List.length_append]
        omega
      obtain ⟨p,a⟩ := sound (w:=q) j
      exact ⟨.more g v p,by rw [e,t,a,packet,List.append_assoc]⟩
termination_by w.length

theorem accepted (w : Bits) : scan .row w = .ok ↔ ∃ p, w=packet p := by
  refine ⟨sound,?_⟩
  rintro ⟨p,rfl⟩
  exact complete p

end BitRace.PowerClass.Stretch.Sparse

namespace BitRace.PowerClass.Stretch.Sparse
open Replay

def echo : Exchange.Rule Parser 0 1 where
  tagged := false
  cell q c := (step q (c.val.head?.getD false),⟨c.val,c.property.le⟩)
  final _ := ⟨[],by decide⟩

def chunks (w : Bits) : List (Column 1) := w.map fun x => ⟨[x],rfl⟩

theorem glue (w : Bits) : Exchange.input false (chunks w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change b :: Exchange.input false (chunks bs) = _
    rw [ih]

theorem echo_eq (q : Parser) (w : Bits) : Exchange.map echo q (chunks w) = (scan q w,w) := by
  induction w generalizing q with
  | nil => rfl
  | cons b bs ih =>
    change ((Exchange.map echo (step q b) (chunks bs)).1,
      [b] ++ (Exchange.map echo (step q b) (chunks bs)).2) = _
    rw [ih]
    rfl

theorem one_run {S : Type} {L : S → Cmd S} {tree : Tree} {bits coins : Bits}
    (go : Parser → S) (q : Parser)
    (r : Runs L (go (scan q bits)) coins bits [] tree) :
    Runs (Exchange.table echo go L) (.inl (.next q)) coins bits []
      (timed (4*bits.length+2) tree) := by
  have ok : Exchange.Good echo.tagged (chunks bits) := fun _ _ h => by contradiction
  have got := Exchange.run (L:=L) (tree:=tree) (w:=coins) echo go q (chunks bits) ok
    (by rw [echo_eq];exact r)
  change Runs _ _ _ (Exchange.input false (chunks bits)) [] _ at got
  rw [glue,echo_eq,Exchange.bill] at got
  have sz : (chunks bits).length=bits.length := List.length_map _
  rw [sz] at got
  change Runs _ _ _ _ [] (timed ((0+1)*bits.length+3*bits.length+2) tree) at got
  rw [show (0+1)*bits.length+3*bits.length+2=4*bits.length+2 by omega] at got
  exact got

theorem reject {S : Type} {L : S → Cmd S} {tree : Tree} {bits coins : Bits}
    (yes no : S) (invalid : ¬ ∃ p, bits=packet p)
    (r : Runs L no coins bits [] tree) :
    Runs (Exchange.table echo (fun q => if q=.ok then yes else no) L)
      (.inl (.next .row)) coins bits [] (timed (4*bits.length+2) tree) := by
  apply one_run
  rw [ite_eq_right (mt (accepted bits).mp invalid)]
  exact r

theorem valid {S : Type} {L : S → Cmd S} {tree : Tree} {coins : Bits}
    (yes no : S) (p : Tape) (r : Runs L yes coins (packet p) [] tree) :
    Runs (Exchange.table echo (fun q => if q=.ok then yes else no) L)
      (.inl (.next .row)) coins (packet p) [] (timed (4*charge p+2) tree) := by
  rw [← packet_size]
  apply one_run
  rw [complete,ite_eq_left rfl]
  exact r

end BitRace.PowerClass.Stretch.Sparse
