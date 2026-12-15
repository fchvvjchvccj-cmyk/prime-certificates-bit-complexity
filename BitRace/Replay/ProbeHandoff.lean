import BitRace.Replay.ProbeRows

/-!
Two paid passes on a validated E3 frame. High to low: four B pops and
five A pushes per row. Low to high: five A pops and nine B pushes per
row. The two pop-at-empty commands jump directly to a counter that
retains the entire finite summary, then to an arbitrary kernel counter.

The four raw rails and the physical mark are fixed, not supplied by an
oracle. The five *additional* rails are the outputs of a fixed finite
transducer. Neither correctness of its arithmetic nor the time of its
consumer is assumed by the machine equation. All decoding functions in
this file describe stack contents; they are not run as free instructions.
-/
namespace BitRace.Replay.ProbeCold.Duplex

open Arithmetic
open PaidRows (Cell Phase beginRow waitU waitB waitA sendBit emission cell)

abbrev Stamp := Cell × Bool
abbrev Extra := Bool × Bool × Bool × Bool × Bool
abbrev Wide := Cell × Extra

def four (r : Cell) : Bits := [r.1,r.2.1,r.2.2.1,r.2.2.2]
def five (z : Stamp) : Bits := four z.1 ++ [z.2]
def nine (z : Wide) : Bits :=
  four z.1 ++ [z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2]

def parseA : Bits → List Stamp
  | a::b::u::v::m::xs => ((a,b,u,v),m) :: parseA xs
  | _ => []

def parseB : Bits → List Wide
  | w::d::c::i::f::v::u::b::a::xs => ((a,b,u,v),(f,i,c,d,w)) :: parseB xs
  | _ => []

theorem readA_exact (zs : List Stamp) :
    parseA (zs.flatMap five) = zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    change z :: parseA (zs.flatMap five) = z::zs
    rw [ih]

theorem readB_aux (zs : List Wide) (b : Bits) :
    parseB ((zs.flatMap nine).reverse ++ b) = zs.reverse ++ parseB b := by
  induction zs generalizing b with
  | nil => rfl
  | cons z zs ih =>
    rewrite [List.flatMap_cons,List.reverse_append,List.append_assoc,ih,
      List.reverse_cons,List.append_assoc]
    rfl

theorem readB_exact (zs : List Wide) :
    parseB (zs.flatMap nine).reverse = zs.reverse := by
  have e := readB_aux zs []
  rw [List.append_nil,show parseB [] = [] from rfl,List.append_nil] at e
  exact e

def projectA (a : Bits) : Bits :=
  ((parseA a).flatMap (fun z => four z.1)).reverse
def projectB (b : Bits) : Bits :=
  ((parseB b).reverse.flatMap (fun z => four z.1)).reverse

structure Machine (S T : Type) where
  seed : S
  absorb : S → Stamp → S
  turn : Option Bool → S → T
  advance : T → Stamp → T
  extra : T → Stamp → Extra

abbrev High (S : Type) := Option Bool × S
variable {S T : Type} {h k : ℕ}

/-- The very first physical row and the highest set bit of v share
one flag when they coincide. No top-row counter is required. -/
def flag (q : High S) (r : Cell) : Bool :=
  q.1.isNone || (r.2.2.2 && !(q.1.getD false))

def stamp (q : High S) (r : Cell) : Stamp := (r,flag q r)

variable (F : Machine S T)

def start : High S := (none,F.seed)
def tickH (q : High S) (r : Cell) : High S :=
  (some (q.1.getD false || r.2.2.2), F.absorb q.2 (stamp q r))
def pivot (q : High S) : T := F.turn q.1 q.2
def wide (t : T) (z : Stamp) : Wide := (z.1,F.extra t z)

def summary : Bool → List Tri → High S
  | _,[] => start F
  | c,r::rs => tickH F (summary (debt c r) rs) (cell c r)

def tags : Bool → List Tri → List Stamp
  | _,[] => []
  | c,r::rs => stamp (summary F (debt c r) rs) (cell c r) :: tags (debt c r) rs

def finish : T → List Stamp → T
  | t,[] => t
  | t,z::zs => finish (F.advance t z) zs

def extras : T → List Stamp → List Wide
  | _,[] => []
  | t,z::zs => wide F t z :: extras (F.advance t z) zs

theorem tags_four (c : Bool) (rs : List Tri) :
    (tags F c rs).flatMap (fun z => four z.1) = quad c rs := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    rewrite [tags,List.flatMap_cons,ih]
    rfl

theorem extras_four (t : T) (zs : List Stamp) :
    (extras F t zs).flatMap (fun z => four z.1) =
      zs.flatMap (fun z => four z.1) := by
  induction zs generalizing t with
  | nil => rfl
  | cons z zs ih =>
    rewrite [extras,List.flatMap_cons,List.flatMap_cons,ih]
    rfl

theorem tags_length (c : Bool) (rs : List Tri) :
    (tags F c rs).length = rs.length := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih => rw [tags,List.length_cons,ih,List.length_cons]

theorem extras_length (t : T) (zs : List Stamp) :
    ((extras F t zs).flatMap nine).length = 9*zs.length := by
  induction zs generalizing t with
  | nil => rfl
  | cons z zs ih =>
    rewrite [extras,List.flatMap_cons,List.length_append,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]
    rfl

def marked (p : List Pair) := tags F (fields p).2.debt (fields p).1
def middle (p : List Pair) := pivot F (summary F (fields p).2.debt (fields p).1)
def exitReg (p : List Pair) := finish F (middle F p) (marked F p)
def aTape (p : List Pair) := (marked F p).flatMap five
def bTape (p : List Pair) := ((extras F (middle F p) (marked F p)).flatMap nine).reverse

theorem marked_length (p : List Pair) : (marked F p).length = p.length := by
  rw [marked,tags_length]
  exact rows_length _ _

theorem a_length (p : List Pair) : (aTape F p).length = 5*p.length := by
  have l (zs : List Stamp) : (zs.flatMap five).length = 5*zs.length := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      rewrite [List.flatMap_cons,List.length_append,ih,List.length_cons,
        Nat.mul_succ,Nat.add_comm]
      rfl
  rw [aTape,l,marked_length]

theorem b_length (p : List Pair) : (bTape F p).length = 9*p.length := by
  rw [bTape,List.length_reverse,extras_length,marked_length]

theorem rawA (p : List Pair) : projectA (aTape F p) = frame p := by
  rw [projectA,aTape,readA_exact,marked,tags_four,frame]

theorem rawB (p : List Pair) : projectB (bTape F p) = frame p := by
  rw [projectB,bTape,readB_exact,List.reverse_reverse,extras_four,marked,tags_four,frame]

/-! The two alphabets below are fixed before n. The high receiver needs
1+2+4+8 read states and 16*5 write states; the return path needs
1+2+4+8+16 read states and 32*9 write states. -/
abbrev LowPhase :=
  Unit ⊕ (Bool ⊕ (Pair ⊕ (Tri ⊕ (Cell ⊕ (Stamp × Fin 9)))))
abbrev Addr (S T : Type) (k : ℕ) :=
  ((High S × Phase 4) ⊕ (T × LowPhase)) ⊕ Fin (k+1)

def left (q : High S) (s : Phase 4) : Addr S T k := .inl (.inl (q,s))
def right (t : T) (s : LowPhase) : Addr S T k := .inl (.inr (t,s))

def beginLow : LowPhase := .inl ()
def gotA (a : Bool) : LowPhase := .inr (.inl a)
def gotB (a b : Bool) : LowPhase := .inr (.inr (.inl (a,b)))
def gotU (a b u : Bool) : LowPhase := .inr (.inr (.inr (.inl (a,b,u))))
def gotV (r : Cell) : LowPhase := .inr (.inr (.inr (.inr (.inl r))))
def give (z : Stamp) (i : Fin 9) : LowPhase :=
  .inr (.inr (.inr (.inr (.inr (z,i)))))

def sending : LowPhase → Option (Stamp × Fin 9)
  | .inr (.inr (.inr (.inr (.inr v)))) => some v
  | _ => none

theorem state_count (S T : Type) [Fintype S] [Fintype T] (k : ℕ) :
    Fintype.card (Addr S T k) = 285*Fintype.card S + 319*Fintype.card T + (k+1) := by
  simp only [Addr,High,Phase,LowPhase,Pair,Tri,Cell,Stamp,Fintype.card_prod,
    Fintype.card_sum,Fintype.card_option,Fintype.card_bool,Fintype.card_unit,
    Fintype.card_fin]
  ring

theorem allocate [Fintype S] [Fintype T] (k : ℕ) :
    ∃ h : ℕ, ∃ e : Addr S T k ≃ Fin (h+1), e (left (start F) beginRow) = 0 := by
  classical
  let h := Fintype.card (Addr S T k) - 1
  have hp : 0 < Fintype.card (Addr S T k) :=
    Fintype.card_pos_iff.mpr ⟨.inr 0⟩
  let e : Addr S T k ≃ Fin (h+1) := Fintype.equivFinOfCardEq (by unfold h; omega)
  exact ⟨h,e.trans (Equiv.swap (e (left (start F) beginRow)) 0),by simp⟩

def popH (q : High S) : Phase 4 → Option Bool → Addr S T k
  | .inl _, none => right (pivot F q) beginLow
  | .inl _, some v => left q (waitU v)
  | .inr (.inl v), some u => left q (waitB v u)
  | .inr (.inr (.inl (v,u))), some b => left q (waitA v u b)
  | .inr (.inr (.inr (.inl (v,u,b)))), some a => left q (sendBit (a,b,u,v) 4)
  | _,_ => .inr 0

def afterH (q : High S) (r : Cell) : Fin 5 → Addr S T k
  | ⟨0,_⟩ => left (tickH F q r) beginRow
  | ⟨i+1,hi⟩ => left q (sendBit r ⟨i,Nat.lt_trans (Nat.lt_succ_self _) hi⟩)

def bitH (q : High S) (r : Cell) (i : Fin 5) : Bool :=
  (five (stamp q r))[i.val]'(show i.val<5 from i.isLt)

def back (t : T) (z : Stamp) := (nine (wide F t z)).reverse

theorem back_length (t : T) (z : Stamp) : (back F t z).length = 9 := by
  rewrite [back,List.length_reverse]
  rfl

def bitL (t : T) (z : Stamp) (i : Fin 9) : Bool :=
  (back F t z)[i.val]'(by rw [back_length]; exact i.isLt)

def afterL (t : T) (z : Stamp) : Fin 9 → Addr S T k
  | ⟨0,_⟩ => right (F.advance t z) beginLow
  | ⟨i+1,hi⟩ => right t (give z ⟨i,Nat.lt_trans (Nat.lt_succ_self _) hi⟩)

variable (go : T → Fin (k+1))

def popL (t : T) : LowPhase → Option Bool → Addr S T k
  | .inl _, none => .inr (go t)
  | .inl _, some a => right t (gotA a)
  | .inr (.inl a), some b => right t (gotB a b)
  | .inr (.inr (.inl (a,b))), some u => right t (gotU a b u)
  | .inr (.inr (.inr (.inl (a,b,u)))), some v => right t (gotV (a,b,u,v))
  | .inr (.inr (.inr (.inr (.inl r)))), some m => right t (give (r,m) 8)
  | _,_ => .inr 0

variable (e : Addr S T k ≃ Fin (h+1)) (K : Code k)

def native : Addr S T k → Instr h
  | .inr i => ((K i).1,(K i).2.1,fun d => e (.inr ((K i).2.2 d)))
  | .inl (.inl (q,s)) =>
    match emission s with
    | none => (6,false,fun d => e (popH F q s d))
    | some (r,i) => (3,bitH q r i,fun _ => e (afterH F q r i))
  | .inl (.inr (t,s)) =>
    match sending s with
    | none => (4,false,fun d => e (popL go t s d))
    | some (z,i) => (5,bitL F t z i,fun _ => e (afterL F t z i))

def table : Code h := fun i => native F go e K (e.symm i)

theorem lookup (s : Addr S T k) : table F go e K (e s) = native F go e K s := by
  simp [table]

/-- All selected addresses are genuine K counters, even if the first instruction
there reads coins, writes a bit, or halts. This is not an op1 reboot. -/
theorem inside (g : Bool) (fuel : ℕ) (i : Fin (k+1)) (x y a b o : Bits) :
    evolve (table F go e K) g fuel (e (.inr i)) x y a b o =
    evolve K g fuel i x y a b o := by
  induction fuel generalizing i x y a b o with
  | zero => rfl
  | succ u ih =>
    have op : table F go e K (e (.inr i)) =
        ((K i).1,(K i).2.1,fun d => e (.inr ((K i).2.2 d))) :=
      lookup F go e K (.inr i)
    rw [step,step K,op]
    generalize K i = ins
    rcases ins with ⟨⟨v,hv⟩,bit,j⟩
    have splitOp : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 := by omega
    rcases splitOp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ih]

variable (g : Bool) (y : Bits)

def view (s : Addr S T k) (u : ℕ) (a b : Bits) :=
  evolve (table F go e K) g u (e s) [] y a b []

theorem readH (q : High S) (s : Phase 4) (free : emission s = none)
    (u : ℕ) (a b : Bits) :
    view F go e K g y (left q s) u a b =
    view F go e K g y (popH F q s b.head?) (u-1) a b.tail := by
  cases u with
  | zero => rfl
  | succ u =>
    unfold view
    rewrite [step,lookup,left,native,free]
    rfl

theorem readL (t : T) (s : LowPhase) (free : sending s = none)
    (u : ℕ) (a b : Bits) :
    view F go e K g y (right t s) u a b =
    view F go e K g y (popL go t s a.head?) (u-1) a.tail b := by
  cases u with
  | zero => rfl
  | succ u =>
    unfold view
    rewrite [step,lookup,right,native,free]
    rfl

theorem pushH (q : High S) (r : Cell) (i : Fin 5) (u : ℕ) (a b : Bits) :
    view F go e K g y (left q (sendBit r i)) u a b =
    view F go e K g y (afterH F q r i) (u-1) (bitH q r i::a) b := by
  cases u with
  | zero => rfl
  | succ u =>
    unfold view
    rewrite [step,lookup]
    rfl

theorem pushL (t : T) (z : Stamp) (i : Fin 9) (u : ℕ) (a b : Bits) :
    view F go e K g y (right t (give z i)) u a b =
    view F go e K g y (afterL F t z i) (u-1) a (bitL F t z i::b) := by
  cases u with
  | zero => rfl
  | succ u =>
    unfold view
    rewrite [step,lookup]
    rfl

theorem emitH (q : High S) (r : Cell) (i : ℕ) (hi : i<5) (u : ℕ) (a b : Bits) :
    view F go e K g y (left q (sendBit r ⟨i,hi⟩)) u a b =
    view F go e K g y (left (tickH F q r) beginRow) (u-(i+1))
      ((five (stamp q r)).take (i+1) ++ a) b := by
  induction i generalizing u a with
  | zero =>
    have ok : 0 < (five (stamp q r)).length := hi
    rewrite [pushH,List.take_succ_eq_append_getElem ok]
    rfl
  | succ i ih =>
    have lt : i<5 := Nat.lt_trans (Nat.lt_succ_self _) hi
    have ok : i+1 < (five (stamp q r)).length := hi
    rw [pushH,List.take_succ_eq_append_getElem ok,List.append_assoc]
    change view F go e K g y (left q (sendBit r ⟨i,lt⟩)) (u-1)
      (bitH q r ⟨i+1,hi⟩::a) b = _
    rewrite [ih lt,Nat.sub_sub,show 1+(i+1)=i+1+1 by omega]
    rfl

theorem emitL (t : T) (z : Stamp) (i : ℕ) (hi : i<9) (u : ℕ) (a b : Bits) :
    view F go e K g y (right t (give z ⟨i,hi⟩)) u a b =
    view F go e K g y (right (F.advance t z) beginLow) (u-(i+1)) a
      ((back F t z).take (i+1) ++ b) := by
  induction i generalizing u b with
  | zero =>
    have ok : 0 < (back F t z).length := by rw [back_length]; exact hi
    rewrite [pushL,List.take_succ_eq_append_getElem ok]
    rfl
  | succ i ih =>
    have lt : i<9 := Nat.lt_trans (Nat.lt_succ_self _) hi
    have ok : i+1 < (back F t z).length := by rw [back_length]; exact hi
    rw [pushL,List.take_succ_eq_append_getElem ok,List.append_assoc]
    change view F go e K g y (right t (give z ⟨i,lt⟩)) (u-1) a
      (bitL F t z ⟨i+1,hi⟩::b) = _
    rewrite [ih lt,Nat.sub_sub,show 1+(i+1)=i+1+1 by omega]
    rfl

theorem columnH (q : High S) (i j t v : Bool) (u : ℕ) (a b : Bits) :
    view F go e K g y (left q beginRow) u a (v::t::j::i::b) =
    view F go e K g y (left (tickH F q (i,j,t,v)) beginRow) (u-9)
      (five (stamp q (i,j,t,v)) ++ a) b := by
  rw [readH F go e K g y q beginRow rfl]
  change view F go e K g y (left q (waitU v)) (u-1) a (t::j::i::b) = _
  rw [readH F go e K g y q (waitU v) rfl]
  change view F go e K g y (left q (waitB v t)) (u-1-1) a (j::i::b) = _
  rw [readH F go e K g y q (waitB v t) rfl]
  change view F go e K g y (left q (waitA v t j)) (u-1-1-1) a (i::b) = _
  rw [readH F go e K g y q (waitA v t j) rfl]
  change view F go e K g y (left q (sendBit (i,j,t,v) ⟨4,by decide⟩))
    (u-1-1-1-1) a b = _
  rewrite [emitH,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub]
  rfl

theorem columnL (t : T) (z : Stamp) (u : ℕ) (a b : Bits) :
    view F go e K g y (right t beginLow) u (five z ++ a) b =
    view F go e K g y (right (F.advance t z) beginLow) (u-14) a (back F t z ++ b) := by
  rcases z with ⟨⟨i,j,l,v⟩,m⟩
  rw [readL F go e K g y t beginLow rfl]
  change view F go e K g y (right t (gotA i)) (u-1) (j::l::v::m::a) b = _
  rw [readL F go e K g y t (gotA i) rfl]
  change view F go e K g y (right t (gotB i j)) (u-1-1) (l::v::m::a) b = _
  rw [readL F go e K g y t (gotB i j) rfl]
  change view F go e K g y (right t (gotU i j l)) (u-1-1-1) (v::m::a) b = _
  rw [readL F go e K g y t (gotU i j l) rfl]
  change view F go e K g y (right t (gotV (i,j,l,v))) (u-1-1-1-1) (m::a) b = _
  rw [readL F go e K g y t (gotV (i,j,l,v)) rfl]
  change view F go e K g y (right t (give ((i,j,l,v),m) ⟨8,by decide⟩))
    (u-1-1-1-1-1) a b = _
  rewrite [emitL,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,
    List.take_of_length_le (Nat.le_of_eq (back_length F t ((i,j,l,v),m)))]
  rfl

/-- Both transfers allow an arbitrary untouched suffix. The two empty
reads below are invoked only on physically empty stacks. -/
theorem transferH (c : Bool) (rs : List Tri) (u : ℕ) (a b : Bits) :
    view F go e K g y (left (start F) beginRow) u a ((quad c rs).reverse ++ b) =
    view F go e K g y (left (summary F c rs) beginRow) (u-9*rs.length)
      ((tags F c rs).flatMap five ++ a) b := by
  induction rs generalizing c b with
  | nil => simp [quad,summary,tags]
  | cons r rs ih =>
    have rev : (quad c (r::rs)).reverse ++ b = (quad (debt c r) rs).reverse ++
        (upper c r::r.2.2::r.2.1::r.1::b) := by
      simp [quad,List.reverse_cons,List.append_assoc]
    rewrite [rev,ih,columnH,tags,List.flatMap_cons,summary,Nat.sub_sub,List.length_cons,
      Nat.mul_succ,List.append_assoc]
    rfl

theorem transferL (t : T) (zs : List Stamp) (u : ℕ) (a b : Bits) :
    view F go e K g y (right t beginLow) u (zs.flatMap five ++ a) b =
    view F go e K g y (right (finish F t zs) beginLow) (u-14*zs.length)
      a (((extras F t zs).flatMap nine).reverse ++ b) := by
  induction zs generalizing t u b with
  | nil => simp [extras,finish]
  | cons z zs ih =>
    rewrite [List.flatMap_cons,List.append_assoc,columnL,ih,finish,extras,
      List.flatMap_cons,List.reverse_append,List.append_assoc,Nat.sub_sub,
      List.length_cons,Nat.mul_succ,show 14+14*zs.length=14*zs.length+14 by omega]
    rfl

theorem turn_step (q : High S) (u : ℕ) (a : Bits) :
    view F go e K g y (left q beginRow) u a [] =
    view F go e K g y (right (pivot F q) beginLow) (u-1) a [] := by
  rewrite [readH F go e K g y q beginRow rfl]
  rfl

theorem exit_step (t : T) (u : ℕ) (b : Bits) :
    view F go e K g y (right t beginLow) u [] b =
    evolve K g (u-1) (go t) [] y [] b [] := by
  rw [readL F go e K g y t beginLow rfl]
  exact inside F go e K g (u-1) (go t) [] y [] b []

theorem forward_pass (entry : e (left (start F) beginRow) = 0)
    (p : List Pair) (u : ℕ) :
    evolve (table F go e K) g u 0 [] y [] (frame p) [] =
    view F go e K g y (right (middle F p) beginLow) (u-(9*p.length+1))
      (aTape F p) [] := by
  have eq := transferH F go e K g y (fields p).2.debt (fields p).1 u [] []
  have l : (fields p).1.length = p.length := rows_length _ _
  rw [List.append_nil,List.append_nil,l,turn_step,Nat.sub_sub] at eq
  rw [← entry]
  exact eq

theorem return_pass (p : List Pair) (u : ℕ) :
    view F go e K g y (right (middle F p) beginLow) u (aTape F p) [] =
    evolve K g (u-(14*p.length+1)) (go (exitReg F p)) [] y [] (bTape F p) [] := by
  have eq := transferL F go e K g y (middle F p) (marked F p) u [] []
  rw [List.append_nil,List.append_nil,marked_length,exit_step,Nat.sub_sub] at eq
  exact eq

theorem enter (entry : e (left (start F) beginRow) = 0) (p : List Pair) (u : ℕ) :
    evolve (table F go e K) g u 0 [] y [] (frame p) [] =
    evolve K g (u-(23*p.length+2)) (go (exitReg F p)) [] y [] (bTape F p) [] := by
  rw [forward_pass F go e K g y entry,return_pass,Nat.sub_sub,
    show 9*p.length+1+(14*p.length+1)=23*p.length+2 by omega]

/-- A single finite code for all lengths, both modes, all secondary tapes
and all fuels. Outside the routed domain the local recognizer simply
fails. A full prime generator must implement its own fallback. -/
theorem schedule [Fintype S] [Fintype T] :
    ∃ h : ℕ, ∃ P : Code h, ∀ n : ℕ,
      (∀ j Q, Domain n j Q → ∃ p x, Shape n p x ∧ p.length=j ∧
        dataQ (projectA (aTape F p))=Q ∧ dataQ (projectB (bTape F p))=Q ∧
        (aTape F p).length=5*j ∧ (bTape F p).length=9*j ∧
        ∀ (mode : Bool) (extra : Bits) (u : ℕ),
          run h P mode n extra u =
          evolve K mode (u-(n.size+45*j+8)) (go (exitReg F p))
            [] extra [] (bTape F p) []) ∧
      ((¬∃ j Q, Domain n j Q) → ∃ d, 1 ≤ d ∧ d ≤ 9*n.size+7 ∧
        ∀ (mode : Bool) (extra : Bits) (u : ℕ),
          run h P mode n extra u =
            if d ≤ u then (if mode && !extra.isEmpty then none else some (false,[]))
            else none) := by
  obtain ⟨h,e₁,entry⟩ := allocate F k
  obtain ⟨k₂,P,main⟩ := program (table F go e₁ K)
  refine ⟨k₂,P,fun n => ?_⟩
  constructor
  · intro j Q dom
    obtain ⟨p,x,shape,hj,hq⟩ := Arithmetic.reverse dom
    refine ⟨p,x,shape,hj,?_,?_,?_,?_,?_⟩
    · rw [rawA,decoded_frame shape,hq]
    · rw [rawB,decoded_frame shape,hq]
    · rw [a_length,hj]
    · rw [b_length,hj]
    · intro mode extra u
      rw [(main n).1 p x shape,enter F go e₁ K mode extra entry,hj,Nat.sub_sub,fee,
        show n.size+22*j+6+(23*j+2)=n.size+45*j+8 by omega]
  · intro miss
    apply (main n).2
    rintro ⟨p,x,shape⟩
    exact miss ⟨p.length,decoded p,forward shape⟩

/-- The extra 34 is an arithmetic allowance for 32 secondary bit reads,
a physical end check and one halt, not an implementation of these or
of the expensive kernel. -/
theorem prefix_room {n j Q : ℕ} (dom : Domain n j Q) (big : 65 ≤ n.size) :
    n.size+45*j+8+34 ≤ 16*n.size+42 ∧
    16*n.size+42 < n.size*(n.size/2+1) := by
  have w := min_width dom
  have m := Nat.mul_le_mul_left n.size (show 33 ≤ n.size/2+1 by omega)
  omega

end BitRace.Replay.ProbeCold.Duplex
