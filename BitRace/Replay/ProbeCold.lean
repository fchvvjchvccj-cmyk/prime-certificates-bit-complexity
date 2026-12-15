import BitRace.Model

/-!
P2 · E3 probe cold handoff.

The parser is one finite table for every width. Its input is Model.run's
little-endian n.bits, never an extra tape. It has no toss or output
instruction. Failure is one rejecting halt, not an assertion of compositeness.
On a good frame its last pop or EOF read jumps directly to kernel pc 0.
The kernel receives x=[], A=[], B=the four tracks (most significant first),
the original second word and an empty output. All subsequent conversion,
arithmetic, checking, retries and output are charged to the kernel.

No assumption on any particular witness, on primality, or on the speed of
the kernel is needed for the fuel equalities. Shape is a concrete bit-level
predicate, not an assertion of a run or of coverage of all primes.
-/
namespace BitRace.Replay.ProbeCold

/- Source map, not a new opcode or a claimed build of FirstHalt:
BitRace.Model uses a local loop. In the project file
lean/Conjectures/PrimeCertificates/FasterUniformBitRace/FirstHalt.lean
(blob R0002) the corresponding names are
BitRace.loop, BitRace.run_eq_loop and BitRace.loop_step. These bodies are
unchanged after renaming them to evolve, start_eq and step in this local
namespace and translating one doc comment. Both proofs are definitional. -/
def evolve {k : ℕ} (P : Code k) (coins : Bool) (t : ℕ) :=
  Nat.rec (motive := fun _ => Fin (k+1) → Bits → Bits → Bits → Bits → Bits →
      Option (Bool × Bits))
    (fun _ _ _ _ _ _ => none)
    (fun _ recStep pc x y a b o =>
      let ins := P pc
      let bit := ins.2.1
      let jump := ins.2.2
      let go := recStep (jump none)
      match ins.1.val with
      | 0 => if coins && !y.isEmpty then none else some (bit,o.reverse)
      | 1 => recStep (jump x.head?) x.tail y a b o
      | 2 => if coins && y.isEmpty then none else recStep (jump y.head?) x y.tail a b o
      | 3 => go x y (bit::a) b o
      | 4 => recStep (jump a.head?) x y a.tail b o
      | 5 => go x y a (bit::b) o
      | 6 => recStep (jump b.head?) x y a b.tail o
      | _ => go x y a b (bit::o)) t

/-- The initial expression is definitionally the exact machine from Model. -/
theorem start_eq (k : ℕ) (P : Code k) (coins : Bool) (n : ℕ) (w : Bits) (t : ℕ) :
    run k P coins n w t = evolve P coins t 0 n.bits w [] [] [] := rfl

theorem step {k : ℕ} (P : Code k) (coins : Bool) (t : ℕ) (pc : Fin (k+1))
    (x y a b o : Bits) : evolve P coins (t+1) pc x y a b o =
    let ins := P pc
    let bit := ins.2.1
    let jump := ins.2.2
    let go := evolve P coins t (jump none)
    match ins.1.val with
    | 0 => if coins && !y.isEmpty then none else some (bit,o.reverse)
    | 1 => evolve P coins t (jump x.head?) x.tail y a b o
    | 2 => if coins && y.isEmpty then none else evolve P coins t (jump y.head?) x y.tail a b o
    | 3 => go x y (bit::a) b o
    | 4 => evolve P coins t (jump a.head?) x y a.tail b o
    | 5 => go x y a (bit::b) o
    | 6 => evolve P coins t (jump b.head?) x y a b.tail o
    | _ => go x y a b (bit::o) := by rfl

abbrev Pair := Bool × Bool
abbrev Tri := Bool × Bool × Bool

/-- q0 full, all q1 zero, all q1 one, q1 penultimate, first bit, borrow. -/
structure Flags where
  allLo : Bool
  zero : Bool
  full : Bool
  pen : Bool
  first : Bool
  debt : Bool
  deriving Fintype

def initFlags (f : Bool) : Flags := ⟨f,true,true,true,true,true⟩

def digit (f : Flags) (a u : Bool) : Bool := ((a != f.debt) != u)

def update (f : Flags) (a u : Bool) : Flags :=
  let d := digit f a u
  ⟨f.allLo, f.zero && !d, f.full && d, f.pen && (d != f.first), false,
   (!a && f.debt) || (u && (a == f.debt))⟩

def bad (f : Flags) : Bool :=
  (f.zero && !f.allLo) || f.full || (f.pen && f.allLo)

def upper (c : Bool) (r : Tri) := (r.2.1 != c)
def debt (c : Bool) (r : Tri) := (!r.2.1 && c)

inductive Early where
  | scan (s : Fin 4)
  | mark (s : Fin 4)
  | take (first full : Bool)
  | read (full : Bool)
  | put (d full : Bool)
  deriving Fintype

inductive Turn where
  | pop (low flag : Bool)
  | put (low flag d : Bool)
  deriving Fintype

inductive Mid where
  | take (f : Flags)
  | read (f : Flags) (a : Bool)
  | putA (f : Flags) (r : Tri)
  | putB (f : Flags) (b u : Bool)
  | putU (f : Flags) (u : Bool)
  deriving Fintype

inductive Last where
  | take (c eof : Bool)
  | second (c eof a : Bool)
  | third (c eof a b : Bool)
  | read (c : Bool) (r : Tri)
  | putA (c eof : Bool) (r : Tri) (v : Bool)
  | putB (c eof : Bool) (b u v : Bool)
  | putU (c eof u v : Bool)
  | putV (c eof v : Bool)
  | endRead
  deriving Fintype

abbrev State := Early ⊕ (Turn ⊕ (Mid ⊕ Last))
abbrev Site := State ⊕ Bool
abbrev View := Site × Bits × Bits × Bits

def early (q : Early) : Site := .inl (.inl q)
def turn (q : Turn) : Site := .inl (.inr (.inl q))
def mid (q : Mid) : Site := .inl (.inr (.inr (.inl q)))
def last (q : Last) : Site := .inl (.inr (.inr (.inr q)))
def no : Site := .inr false
def pass : Site := .inr true
def start : Site := early (.scan 0)

inductive Op where
  | read (j : Option Bool → Site)
  | getA (j : Option Bool → Site)
  | getB (j : Option Bool → Site)
  | putA (d : Bool) (q : Site)
  | putB (d : Bool) (q : Site)

def cap (s : Fin 4) (j : ℕ) : Fin 4 := ⟨min 3 (s.val+j), by omega⟩

def headOp : Early → Op
  | .scan s => .read fun
    | none => no
    | some true => early (.mark (cap s 1))
    | some false => if s = 3 then early (.take true true) else no
  | .mark s => .putA true (early (.scan s))
  | .take first f => .getA fun
    | none => turn (.pop true f)
    | some _ => if first then early (.put true f) else early (.read f)
  | .read f => .read fun
    | none => no
    | some d => early (.put (!d) (f && !d))
  | .put d f => .putB d (early (.take false f))

def resume (low flag : Bool) : Site :=
  if low then mid (.take (initFlags flag)) else last (.take flag false)

def turnOp : Turn → Op
  | .pop low flag => .getB fun
    | none => resume low flag
    | some d => turn (.put low flag d)
  | .put low flag d => .putA d (turn (.pop low flag))

def midOp : Mid → Op
  | .take f => .getA fun
    | none => if bad f then no else turn (.pop false f.debt)
    | some a => mid (.read f a)
  | .read f a => .read fun
    | none => no
    | some u => mid (.putA (update f a u) (a,digit f a u,u))
  | .putA f r => .putB r.1 (mid (.putB f r.2.1 r.2.2))
  | .putB f b u => .putB b (mid (.putU f u))
  | .putU f u => .putB u (mid (.take f))

def choose (c eof : Bool) (r : Tri) (v : Bool) : Site :=
  if v = upper c r then last (.putA (debt c r) eof r v) else no

def lastOp : Last → Op
  | .take c eof => .getA fun
    | none => if c then no else if eof then pass else last .endRead
    | some a => last (.second c eof a)
  | .second c eof a => .getA fun
    | none => no
    | some b => last (.third c eof a b)
  | .third c eof a b => .getA fun
    | none => no
    | some u => if eof then choose c true (a,b,u) false else last (.read c (a,b,u))
  | .read c r => .read fun
    | none => choose c true r false
    | some v => choose c false r v
  | .putA c eof r v => .putB r.1 (last (.putB c eof r.2.1 r.2.2 v))
  | .putB c eof b u v => .putB b (last (.putU c eof u v))
  | .putU c eof u v => .putB u (last (.putV c eof v))
  | .putV c eof v => .putB v (last (.take c eof))
  | .endRead => .read fun
    | none => pass
    | some _ => no

def issue : State → Op
  | .inl q => headOp q
  | .inr (.inl q) => turnOp q
  | .inr (.inr (.inl q)) => midOp q
  | .inr (.inr (.inr q)) => lastOp q

def move (x a b : Bits) : Op → View
  | .read j => (j x.head?,x.tail,a,b)
  | .getA j => (j a.head?,x,a.tail,b)
  | .getB j => (j b.head?,x,a,b.tail)
  | .putA d q => (q,x,d::a,b)
  | .putB d q => (q,x,a,d::b)

inductive Path : ℕ → View → View → Prop where
  | stay {v} : Path 0 v v
  | go {s x a b z t} (next : Path t (move x a b (issue s)) z) :
      Path (t+1) (.inl s,x,a,b) z

theorem Path.join {d m : ℕ} {x y z : View} (a : Path d x y) (b : Path m y z) :
    Path (d+m) x z := by
  induction a with
  | stay => simpa only [Nat.zero_add] using b
  | go _ ih =>
    rw [Nat.succ_add]
    exact .go (ih b)

/-! One finite address space. There is no glue state on success. -/

abbrev Slots (k : ℕ) := State ⊕ (Unit ⊕ Fin (k+1))
variable {k h : ℕ}

def pc (k : ℕ) : Site → Slots k
  | .inl q => .inl q
  | .inr false => .inr (.inl ())
  | .inr true => .inr (.inr 0)

theorem allocation (k : ℕ) :
    ∃ h : ℕ, ∃ e : Slots k ≃ Fin (h+1), e (pc k start) = 0 := by
  classical
  let h := Fintype.card (Slots k) - 1
  have hp : 0 < Fintype.card (Slots k) := Fintype.card_pos_iff.mpr ⟨pc k start⟩
  let e : Slots k ≃ Fin (h+1) := Fintype.equivFinOfCardEq (by unfold h; omega)
  exact ⟨h,e.trans (Equiv.swap (e (pc k start)) 0), by simp⟩

abbrev Instr (h : ℕ) := Fin 8 × Bool × (Option Bool → Fin (h+1))

def raw (j : Site → Fin (h+1)) : Op → Instr h
  | .read f => (1,false,fun d => j (f d))
  | .getA f => (4,false,fun d => j (f d))
  | .getB f => (6,false,fun d => j (f d))
  | .putA d q => (3,d,fun _ => j q)
  | .putB d q => (5,d,fun _ => j q)

variable (e : Slots k ≃ Fin (h+1)) (K : Code k)

def backend (i : Fin (k+1)) : Fin (h+1) := e (.inr (.inr i))

def body : Slots k → Instr h
  | .inl q => raw (fun s => e (pc k s)) (issue q)
  | .inr (.inl _) => (0,false,fun _ => e (pc k no))
  | .inr (.inr i) => ((K i).1,(K i).2.1,fun d => backend e ((K i).2.2 d))

def linked : Code h := fun i => body e K (e.symm i)

theorem fetch (q : Slots k) : linked e K (e q) = body e K q := by
  simp [linked]

/-- Every original kernel program counter and successor address is preserved,
including op7, op2 underflow and the extra-coin check in op0. -/
theorem at_kernel (g : Bool) (u : ℕ) (i : Fin (k+1)) (x y a b o : Bits) :
    evolve (linked e K) g u (backend e i) x y a b o =
    evolve K g u i x y a b o := by
  induction u generalizing i x y a b o with
  | zero => rfl
  | succ u ih =>
    have op : linked e K (backend e i) =
        ((K i).1,(K i).2.1,fun d => backend e ((K i).2.2 d)) :=
      fetch e K (.inr (.inr i))
    rw [step,step K,op]
    generalize K i = ins
    rcases ins with ⟨⟨v,hv⟩,bit,j⟩
    have splitOp : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 := by omega
    rcases splitOp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ih]

def watch (g : Bool) (y o : Bits) (u : ℕ) (v : View) :=
  evolve (linked e K) g u (e (pc k v.1)) v.2.1 y v.2.2.1 v.2.2.2 o

theorem front_step (g : Bool) (y o : Bits) (u : ℕ) (s : State) (x a b : Bits) :
    watch e K g y o (u+1) (.inl s,x,a,b) =
      watch e K g y o u (move x a b (issue s)) := by
  have op : linked e K (e (pc k (.inl s))) =
      raw (fun q => e (pc k q)) (issue s) := fetch e K (.inl s)
  change evolve (linked e K) g (u+1) (e (pc k (.inl s))) x y a b o = _
  rw [step,op]
  cases issue s <;> rfl

theorem spend {t : ℕ} {v w : View} (path : Path t v w)
    (g : Bool) (y o : Bits) (u : ℕ) :
    watch e K g y o u v = watch e K g y o (u-t) w := by
  induction path generalizing u with
  | stay => rfl
  | go _ ih =>
    cases u with
    | zero => rw [Nat.zero_sub]; rfl
    | succ u =>
      rw [front_step,Nat.succ_sub_succ_eq_sub]
      exact ih u

theorem refuse {t : ℕ} {n : ℕ} {x a b : Bits}
    (entry : e (pc k start) = 0)
    (path : Path t (start,n.bits,[],[]) (no,x,a,b))
    (g : Bool) (y : Bits) (u : ℕ) :
    run h (linked e K) g n y u =
      if t+1 ≤ u then
        if g && !y.isEmpty then none else some (false,[])
      else none := by
  rw [start_eq,← entry]
  change watch e K g y [] u (start,n.bits,[],[]) = _
  rw [spend e K path]
  have op : linked e K (e (pc k no)) = (0,false,fun _ => e (pc k no)) :=
    fetch e K (.inr (.inl ()))
  change evolve (linked e K) g (u-t) (e (pc k no)) x y a b [] = _
  cases hd : u-t with
  | zero =>
    rw [ite_eq_right (show ¬t+1 ≤ u by omega)]
    rfl
  | succ d =>
    rw [ite_eq_left (show t+1 ≤ u by omega),step,op]
    rfl

/-! Prefix costs before the high-field checks. -/

theorem leading (j d : ℕ) (s : Fin 4) (x : Bits) :
    Path (2*j)
      (early (.scan s),List.replicate j true ++ x,List.replicate d true,[])
      (early (.scan (cap s j)),x,List.replicate (j+d) true,[]) := by
  induction j generalizing d s with
  | zero =>
    have id : cap s 0 = s := by
      apply Fin.ext
      simp only [cap]
      omega
    rw [id,Nat.zero_add]
    exact .stay
  | succ j ih =>
    have add : cap s (j+1) = cap (cap s 1) j := by
      apply Fin.ext
      simp only [cap]
      omega
    rw [add,show j+1+d = j+(d+1) by omega,show 2*(j+1) = 2*j+2 by omega]
    rw [List.replicate_succ (n:=j),List.cons_append]
    have tail := ih (d+1) (cap s 1)
    rw [List.replicate_succ (n:=d)] at tail
    exact .go (.go tail)

theorem opening (j : ℕ) (x : Bits) (big : 3 ≤ j) :
    Path (2*j+1) (start,List.replicate j true ++ false::x,[],[])
      (early (.take true true),x,List.replicate j true,[]) := by
  have t := leading j 0 0 (false::x)
  have c : cap 0 j = 3 := by
    apply Fin.ext
    change min 3 (0+j) = 3
    omega
  rw [c] at t
  exact t.join (Path.go .stay)

def allBits : Bool → Bits → Bool
  | f, [] => f
  | f, a::l => allBits (f && a) l

def inverted (s : Bits) : Bits := s.map fun d => !d

theorem low_tail (u x b : Bits) (f : Bool) :
    Path (3*u.length+1)
      (early (.take false f),inverted u ++ x,List.replicate u.length true,b)
      (turn (.pop true (allBits f u)),x,[],u.reverse ++ b) := by
  induction u generalizing b f with
  | nil => exact .go .stay
  | cons a u ih =>
    rw [List.length_cons,List.replicate_succ,List.reverse_cons,List.append_assoc,
      show 3*(u.length+1)+1 = 3*u.length+1+3 by omega]
    cases a
    · exact .go (.go (.go (ih (false::b) (f && false))))
    · exact .go (.go (.go (ih (true::b) (f && true))))

theorem low_band (u x : Bits) :
    Path (3*(u.length+1))
      (early (.take true true),inverted u ++ x,List.replicate (u.length+1) true,[])
      (turn (.pop true (allBits true u)),x,[],(true::u).reverse) := by
  rw [List.replicate_succ,List.reverse_cons,show 3*(u.length+1) = 3*u.length+1+2 by omega]
  exact .go (.go (low_tail u x [true] true))

theorem turning (low flag : Bool) (x a b : Bits) :
    Path (2*b.length+1) (turn (.pop low flag),x,a,b)
      (resume low flag,x,b.reverse ++ a,[]) := by
  induction b generalizing a with
  | nil => exact .go .stay
  | cons d b ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,
      show 2*(b.length+1)+1 = 2*b.length+1+2 by omega]
    exact .go (.go (ih (d::a)))

theorem unpack (low flag : Bool) (x l : Bits) :
    Path (2*l.length+1) (turn (.pop low flag),x,[],l.reverse)
      (resume low flag,x,l,[]) := by
  simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using
    turning low flag x [] l.reverse

def compute : Flags → List Pair → List Tri × Flags
  | f, [] => ([],f)
  | f, (a,u)::rest =>
    let more := compute (update f a u) rest
    ((a,digit f a u,u)::more.1,more.2)

def tape : List Tri → Bits
  | [] => []
  | r::rs => r.1 :: r.2.1 :: r.2.2 :: tape rs

theorem rows_length (f : Flags) (u : List Pair) :
    (compute f u).1.length = u.length := by
  induction u generalizing f with
  | nil => rfl
  | cons p u ih =>
    obtain ⟨a,d⟩ := p
    simp only [compute,List.length_cons,ih]

theorem tape_length (rs : List Tri) : (tape rs).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [tape,List.length_cons,ih]
    omega

theorem columns (f : Flags) (u : List Pair) (x b : Bits) :
    Path (5*u.length) (mid (.take f),u.map Prod.snd ++ x,u.map Prod.fst,b)
      (mid (.take (compute f u).2),x,[],(tape (compute f u).1).reverse ++ b) := by
  induction u generalizing f b with
  | nil => exact .stay
  | cons p u ih =>
    obtain ⟨a,d⟩ := p
    rw [List.length_cons,show 5*(u.length+1) = 5*u.length+5 by omega]
    simp only [compute,tape,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .go (.go (.go (.go (.go (ih (update f a d) (d::digit f a d::a::b))))))

theorem check_range (f : Flags) (x b : Bits) (ok : bad f = false) :
    Path 1 (mid (.take f),x,[],b) (turn (.pop false f.debt),x,[],b) := by
  apply Path.go
  change Path 0 ((if bad f then no else turn (.pop false f.debt)),x,[],b) _
  rw [ok]
  exact .stay

/-! The missing most significant bits are zero, not an extra input tape.
The first EOF, whether inside a row or after the last row, costs one read. -/

inductive Fits : Bool → List Tri → Bits → Prop where
  | done : Fits false [] []
  | bit {c r rs x} (rest : Fits (debt c r) rs x) :
      Fits c (r::rs) (upper c r :: x)
  | pad {c r rs} (eq : false = upper c r) (rest : Fits (debt c r) rs []) :
      Fits c (r::rs) []

def quad : Bool → List Tri → Bits
  | _, [] => []
  | c, r::rs => r.1 :: r.2.1 :: r.2.2 :: upper c r :: quad (debt c r) rs

theorem quad_length (c : Bool) (rs : List Tri) :
    (quad c rs).length = 4*rs.length := by
  induction rs generalizing c with
  | nil => rfl
  | cons _ _ ih =>
    simp only [quad,List.length_cons,ih]
    omega

theorem choose_hit (c eof : Bool) (r : Tri) (v : Bool) (x a b : Bits)
    (eq : v = upper c r) :
    Path 4 (choose c eof r v,x,a,b)
      (last (.take (debt c r) eof),x,a,upper c r::r.2.2::r.2.1::r.1::b) := by
  rw [choose,ite_eq_left eq,eq]
  exact .go (.go (.go (.go .stay)))

theorem supplied (c : Bool) (r : Tri) (x a b : Bits) :
    Path 8 (last (.take c false),upper c r::x,r.1::r.2.1::r.2.2::a,b)
      (last (.take (debt c r) false),x,a,upper c r::r.2.2::r.2.1::r.1::b) :=
  .go (.go (.go (.go (choose_hit c false r (upper c r) x a b rfl))))

theorem padded (c eof : Bool) (r : Tri) (a b : Bits) (eq : false = upper c r) :
    Path (if eof then 7 else 8)
      (last (.take c eof),[],r.1::r.2.1::r.2.2::a,b)
      (last (.take (debt c r) true),[],a,upper c r::r.2.2::r.2.1::r.1::b) := by
  have finish := choose_hit c true r false [] a b eq
  cases eof
  · exact .go (.go (.go (.go finish)))
  · exact .go (.go (.go finish))

theorem high_rows {c : Bool} {rs : List Tri} {x : Bits}
    (fit : Fits c rs x) (eof : Bool) (b : Bits) (dry : eof = true → x = []) :
    Path (7*rs.length + x.length + if eof then 1 else 2)
      (last (.take c eof),x,tape rs,b)
      (pass,[],[],(quad c rs).reverse ++ b) := by
  induction fit generalizing eof b with
  | done =>
    cases eof
    · exact .go (.go .stay)
    · exact .go .stay
  | @bit c r rs x _ ih =>
    have h : eof = false := by
      cases eof
      · rfl
      · cases dry rfl
    subst eof
    have trace := (supplied c r x (tape rs) b).join
      (ih false (upper c r::r.2.2::r.2.1::r.1::b) (by simp))
    rw [List.length_cons,List.length_cons]
    change Path (7*(rs.length+1)+(x.length+1)+2) _ _
    rw [show 7*(rs.length+1)+(x.length+1)+2 = 8+(7*rs.length+x.length+2) by omega]
    simp only [quad,tape,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact trace
  | @pad c r rs eq _ ih =>
    have trace := (padded c eof r (tape rs) b eq).join
      (ih true (upper c r::r.2.2::r.2.1::r.1::b) (by simp))
    rw [List.length_cons,show 7*(rs.length+1)+([] : Bits).length+
      (if eof then 1 else 2) = (if eof then 7 else 8)+(7*rs.length+([] : Bits).length+
        (if true then 1 else 2)) by cases eof <;> simp <;> omega]
    simp only [quad,tape,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact trace

def word (p : List Pair) (x : Bits) :=
  List.replicate p.length true ++ (inverted (p.map Prod.fst) ++ (p.map Prod.snd ++ x))

def fields (p : List Pair) := compute (initFlags (allBits true (p.map Prod.fst))) p

def frame (p : List Pair) := (quad (fields p).2.debt (fields p).1).reverse

theorem frame_length (p : List Pair) : (frame p).length = 4*p.length := by
  rw [frame,List.length_reverse,quad_length,fields,rows_length]

theorem word_length (p : List Pair) (x : Bits) :
    (word p x).length = 3*p.length+x.length := by
  simp only [word,inverted,List.length_append,List.length_map,List.length_replicate]
  omega

theorem before_range (d : Bool) (t : List Pair) (x : Bits) (big : 3 ≤ t.length+1) :
    let p := (true,d)::t
    Path (12*p.length+2) (start,word p x,[],[])
      (mid (.take (fields p).2),x,[],(tape (fields p).1).reverse) := by
  let p := (true,d)::t
  let f := allBits true (t.map Prod.fst)
  have a := opening p.length (inverted (t.map Prod.fst) ++ (p.map Prod.snd ++ x)) big
  have b := low_band (t.map Prod.fst) (p.map Prod.snd ++ x)
  rw [List.length_map] at b
  have c := unpack true f (p.map Prod.snd ++ x) (p.map Prod.fst)
  rw [List.length_map] at c
  have z := columns (initFlags f) p x []
  rw [List.append_nil] at z
  have path := ((a.join b).join c).join z
  have clock : 2*p.length+1 + 3*(t.length+1) + (2*p.length+1) + 5*p.length =
      12*p.length+2 := by unfold p; rw [List.length_cons]; omega
  rw [clock] at path
  exact path

/-- A structural witness uses only the low input digits, the accumulated
borrow and the high stream including its zero padding. No cost or machine
hypothesis occurs here. -/
structure Shape (n : ℕ) (p : List Pair) (x : Bits) : Prop where
  low : ∃ d t, p = (true,d)::t
  big : 3 ≤ p.length
  encoded : n.bits = word p x
  rangeOK : bad (fields p).2 = false
  high : Fits (fields p).2.debt (fields p).1 x

def fee (n j : ℕ) := n.size + 22*j + 6

theorem prepared {n : ℕ} {p : List Pair} {x : Bits} (hs : Shape n p x) :
    Path (fee n p.length) (start,n.bits,[],[]) (pass,[],[],frame p) := by
  obtain ⟨d,t,rfl⟩ := hs.low
  let p := (true,d)::t
  let f := (fields p).2
  let rs := (fields p).1
  have a := before_range d t x hs.big
  have b := check_range f x (tape rs).reverse hs.rangeOK
  have c := unpack false f.debt x (tape rs)
  have z := high_rows hs.high false [] (by simp)
  rw [List.append_nil] at z
  have len : rs.length = p.length := rows_length _ _
  have eq : fee n p.length = (12*p.length+2)+1+(2*(tape rs).length+1)+
      (7*rs.length+x.length+(if false then 1 else 2)) := by
    rw [fee,← Nat.size_eq_bits_len,hs.encoded,word_length,tape_length,len]
    change 3*p.length+x.length+22*p.length+6 = _ + (7*p.length+x.length+2)
    omega
  have path := ((a.join b).join c).join z
  change Path (fee n p.length) (start,n.bits,[],[]) (pass,[],[],frame p)
  rw [hs.encoded,eq]
  exact path

/-! Every out-of-format input reaches the rejecting address before the
kernel, with no output or seed consumption. The final op0 is one more step. -/

def Miss (v : View) (limit : ℕ) : Prop :=
  ∃ t x a b, t ≤ limit ∧ Path t v (no,x,a,b)

theorem Miss.weaken {v : View} {m k : ℕ} (a : Miss v m) (bound : m ≤ k) :
    Miss v k := by
  obtain ⟨t,x,l,r,le,path⟩ := a
  exact ⟨t,x,l,r,le.trans bound,path⟩

theorem Miss.after {v w : View} {d m : ℕ} (tail : Miss w m) (before : Path d v w) :
    Miss v (d+m) := by
  obtain ⟨t,x,l,r,le,path⟩ := tail
  exact ⟨d+t,x,l,r,Nat.add_le_add_left le d,before.join path⟩

theorem choose_miss {c e : Bool} {r : Tri} {v : Bool} (x a b : Bits)
    (neq : ¬v = upper c r) : Path 0 (choose c e r v,x,a,b) (no,x,a,b) := by
  rw [choose,ite_eq_right neq]
  exact .stay

def allowance (rs : List Tri) (x : Bits) (eof : Bool) :=
  7*rs.length+x.length+(if eof then 1 else 2)

theorem high_check (rs : List Tri) (c eof : Bool) (x b : Bits)
    (dry : eof = true → x = []) :
    Fits c rs x ∨
      Miss (last (.take c eof),x,tape rs,b) (allowance rs x eof) := by
  induction rs generalizing c eof x b with
  | nil =>
    cases c
    · cases x with
      | nil => exact .inl .done
      | cons d ds =>
        have he : eof = false := by
          cases eof
          · rfl
          · cases dry rfl
        subst eof
        exact .inr ⟨2,ds,[],b,by change 2 ≤ 7*0+(ds.length+1)+2; omega,.go (.go .stay)⟩
    · exact .inr ⟨1,x,[],b,by unfold allowance; split <;> omega,.go .stay⟩
  | cons r rs ih =>
    let out := upper c r::r.2.2::r.2.1::r.1::b
    cases x with
    | nil =>
      by_cases eq : false = upper c r
      · rcases ih (debt c r) true [] out (by simp) with fit | fail
        · exact .inl (.pad eq fit)
        · right
          apply (fail.after (padded c eof r (tape rs) b eq)).weaken
          cases eof <;> simp [allowance] <;> omega
      · right
        cases eof
        · exact ⟨4,[],tape rs,b,by unfold allowance; rw [List.length_cons]; omega,
            .go (.go (.go (.go (choose_miss (e:=true) [] (tape rs) b eq))))⟩
        · exact ⟨3,[],tape rs,b,by unfold allowance; rw [List.length_cons]; omega,
            .go (.go (.go (choose_miss (e:=true) [] (tape rs) b eq)))⟩
    | cons d ds =>
      have he : eof = false := by
        cases eof
        · rfl
        · cases dry rfl
      subst eof
      by_cases eq : d = upper c r
      · subst d
        rcases ih (debt c r) false ds out (by simp) with fit | fail
        · exact .inl (.bit fit)
        · right
          apply (fail.after (supplied c r ds (tape rs) b)).weaken
          simp [allowance]
          omega
      · exact .inr ⟨4,ds,tape rs,b,by unfold allowance; rw [List.length_cons]; omega,
          .go (.go (.go (.go (choose_miss (e:=false) ds (tape rs) b eq))))⟩

theorem too_short_low (i : ℕ) (x b : Bits) (f : Bool) (short : x.length < i) :
    Miss (early (.take false f),x,List.replicate i true,b) (3*x.length+2) := by
  induction x generalizing i f b with
  | nil =>
    cases i with
    | zero => omega
    | succ i =>
      rw [List.replicate_succ]
      exact ⟨2,[],List.replicate i true,b,by decide,.go (.go .stay)⟩
  | cons d x ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [List.length_cons] at short ⊢
      rw [List.replicate_succ]
      have one : Path 3 (early (.take false f),d::x,true::List.replicate i true,b)
          (early (.take false (f && !d)),x,List.replicate i true,(!d)::b) :=
        .go (.go (.go .stay))
      exact ((ih i ((!d)::b) (f && !d) (by omega)).after one).weaken (by omega)

theorem too_short_mid (a x b : Bits) (f : Flags) (short : x.length < a.length) :
    Miss (mid (.take f),x,a,b) (5*x.length+2) := by
  induction x generalizing a f b with
  | nil =>
    cases a with
    | nil => omega
    | cons d a => exact ⟨2,[],a,b,by decide,.go (.go .stay)⟩
  | cons d x ih =>
    cases a with
    | nil => exact (Nat.not_lt_zero _ short).elim
    | cons y a =>
      rw [List.length_cons,List.length_cons] at short
      rw [List.length_cons]
      have one : Path 5 (mid (.take f),d::x,y::a,b)
          (mid (.take (update f y d)),x,a,d::digit f y d::y::b) :=
        .go (.go (.go (.go (.go .stay))))
      exact ((ih a (d::digit f y d::y::b) (update f y d) (by omega)).after one).weaken
        (by omega)

theorem complete_word (n : ℕ) (d : Bool) (t : List Pair) (x : Bits)
    (big : 3 ≤ t.length+1) (enc : n.bits = word ((true,d)::t) x) :
    (∃ p y, Shape n p y) ∨ Miss (start,n.bits,[],[]) (9*n.size+6) := by
  let p := (true,d)::t
  let f := (fields p).2
  let rs := (fields p).1
  have len : rs.length = p.length := rows_length _ _
  have size : n.size = 3*p.length+x.length := by
    rw [← Nat.size_eq_bits_len,enc,word_length]
  have a := before_range d t x big
  cases hr : bad f with
  | true =>
    right
    have r : Path 1 (mid (.take f),x,[],(tape rs).reverse)
        (no,x,[],(tape rs).reverse) := by
      apply Path.go
      change Path 0 ((if bad f then no else turn (.pop false f.debt)),x,[],(tape rs).reverse) _
      rw [hr]
      exact .stay
    rw [enc]
    exact ⟨12*p.length+2+1,x,[],(tape rs).reverse,by omega,a.join r⟩
  | false =>
    rcases high_check rs f.debt false x [] (by simp) with fit | fail
    · exact .inl ⟨p,x,⟨⟨d,t,rfl⟩,big,enc,hr,fit⟩⟩
    · right
      have b := check_range f x (tape rs).reverse hr
      have c := unpack false f.debt x (tape rs)
      have miss := fail.after ((a.join b).join c)
      rw [enc]
      refine miss.weaken ?_
      change 12*p.length+2+1+(2*(tape rs).length+1)+allowance rs x false ≤ _
      rw [tape_length,len,allowance,len]
      change 12*p.length+2+1+(2*(3*p.length)+1)+(7*p.length+x.length+2) ≤ _
      omega

theorem count_word (x : Bits) :
    ∃ j, x = List.replicate j true ∨ ∃ tail, x = List.replicate j true ++ false::tail := by
  induction x with
  | nil => exact ⟨0,.inl rfl⟩
  | cons d x ih =>
    cases d
    · exact ⟨0,.inr ⟨x,rfl⟩⟩
    · obtain ⟨j,h⟩ := ih
      refine ⟨j+1,?_⟩
      rw [List.replicate_succ]
      rcases h with rfl | ⟨t,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨t,rfl⟩

theorem twice (u : Bits) : inverted (inverted u) = u := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    change (!(!d)) :: inverted (inverted u) = d :: u
    rw [ih]
    cases d <;> rfl

theorem split_low {n j : ℕ} (x : Bits) (big : 3 ≤ j+1)
    (enc : n.bits = List.replicate (j+1) true ++ false::x) :
    (∃ p y, Shape n p y) ∨ Miss (start,n.bits,[],[]) (9*n.size+6) := by
  have len : n.size = (j+1)+(x.length+1) := by
    rw [← Nat.size_eq_bits_len,enc,List.length_append,List.length_replicate,List.length_cons]
  by_cases short : x.length < j
  · right
    have a := opening (j+1) x big
    have b : Path 2 (early (.take true true),x,List.replicate (j+1) true,[])
        (early (.take false true),x,List.replicate j true,[true]) := .go (.go .stay)
    rw [enc]
    exact ((too_short_low j x [true] true short).after (a.join b)).weaken (by omega)
  let lo := inverted (x.take j)
  let rest := x.drop j
  have ll : lo.length = j := by
    unfold lo inverted
    rw [List.length_map,List.length_take,min_eq_left (by omega)]
  have split : x = inverted lo ++ rest := by
    unfold lo rest
    rw [twice,List.take_append_drop]
  by_cases short₂ : rest.length < j+1
  · right
    have a := opening (j+1) (inverted lo ++ rest) big
    have b := low_band lo rest
    rw [ll] at b
    have c := unpack true (allBits true lo) rest (true::lo)
    rw [List.length_cons,ll] at c
    have late := too_short_mid (true::lo) rest [] (initFlags (allBits true lo))
      (by rw [List.length_cons,ll]; exact short₂)
    rw [enc,split]
    exact (late.after ((a.join b).join c)).weaken (by omega)
  let m := rest.take (j+1)
  have ml : m.length = j+1 := by
    unfold m
    rw [List.length_take,min_eq_left (by omega)]
  let p := (true::lo).zip m
  have h₁ : p.map Prod.fst = true::lo := List.map_fst_zip (by simp only [List.length_cons,ll,ml,le_refl])
  have h₂ : p.map Prod.snd = m := List.map_snd_zip (by simp only [List.length_cons,ll,ml,le_refl])
  have pl : p.length = j+1 := by
    have ne := congrArg List.length h₁
    rw [List.length_map,List.length_cons,ll] at ne
    exact ne
  have he : n.bits = word p (rest.drop (j+1)) := by
    rw [word,h₁,h₂,pl,enc,split]
    unfold m
    rw [List.take_append_drop]
    rfl
  have hd : ∃ d t, p = (true,d)::t := by
    unfold p
    cases hm : m with
    | nil => rw [hm] at ml; simp at ml
    | cons d ms => exact ⟨d,lo.zip ms,rfl⟩
  obtain ⟨d,t,hp⟩ := hd
  rw [hp] at he pl
  exact complete_word n d t _ (by rw [List.length_cons] at pl; omega) he

theorem classify (n : ℕ) :
    (∃ p y, Shape n p y) ∨ Miss (start,n.bits,[],[]) (9*n.size+6) := by
  obtain ⟨j,h⟩ := count_word n.bits
  rcases h with enc | ⟨x,enc⟩
  · right
    have len : n.size = j := by
      rw [← Nat.size_eq_bits_len,enc,List.length_replicate]
    have a := leading j 0 0 []
    rw [List.append_nil] at a
    rw [enc]
    exact ⟨2*j+1,[],List.replicate j true,[],by omega,a.join (.go .stay)⟩
  by_cases big : 3 ≤ j
  · cases j with
    | zero => omega
    | succ j => exact split_low x big enc
  · right
    have len : n.size = j+(x.length+1) := by
      rw [← Nat.size_eq_bits_len,enc,List.length_append,List.length_replicate,List.length_cons]
    have a := leading j 0 0 (false::x)
    have ne : cap 0 j ≠ 3 := by
      intro he
      have hval := congrArg Fin.val he
      change min 3 (0+j) = 3 at hval
      omega
    have b : Path 1 (early (.scan (cap 0 j)),false::x,List.replicate j true,[])
        (no,x,List.replicate j true,[]) := by
      apply Path.go
      change Path 0 ((if cap 0 j = 3 then early (.take true true) else no),x,
        List.replicate j true,[]) _
      rw [ite_eq_right ne]
      exact .stay
    rw [enc]
    exact ⟨2*j+1,x,List.replicate j true,[],by omega,a.join b⟩

/-! Native composition. No step or read is hidden between the two tables. -/

variable {n : ℕ} {p : List Pair} {x : Bits}

theorem handoff (entry : e (pc k start) = 0) (hs : Shape n p x)
    (g : Bool) (y : Bits) (u : ℕ) :
    run h (linked e K) g n y u =
      evolve K g (u-fee n p.length) 0 [] y [] (frame p) [] := by
  rw [start_eq,← entry]
  change watch e K g y [] u (start,n.bits,[],[]) = _
  rw [spend e K (prepared hs)]
  exact at_kernel e K g _ 0 [] y [] (frame p) []

theorem first_pair (entry : e (pc k start) = 0) (hs : Shape n p x)
    (g : Bool) (y : Bits) (d : ℕ) (out : Bool × Bits) :
    (run h (linked e K) g n y (fee n p.length+d) = some out ∧
      run h (linked e K) g n y (fee n p.length+d-1) = none) ↔
    (evolve K g d 0 [] y [] (frame p) [] = some out ∧
      evolve K g (d-1) 0 [] y [] (frame p) [] = none) := by
  rw [handoff e K entry hs,handoff e K entry hs,
    show fee n p.length+d-fee n p.length = d by omega,
    show fee n p.length+d-1-fee n p.length = d-1 by omega]

theorem missed (entry : e (pc k start) = 0) (miss : ¬∃ p y, Shape n p y) :
    ∃ d, 1 ≤ d ∧ d ≤ 9*n.size+7 ∧ ∀ (g : Bool) (y : Bits) (u : ℕ),
      run h (linked e K) g n y u =
        if d ≤ u then (if g && !y.isEmpty then none else some (false,[])) else none := by
  obtain ⟨t,x,a,b,le,path⟩ := (classify n).resolve_left miss
  exact ⟨t+1,by omega,by omega,refuse e K entry path⟩

theorem unentered (entry : e (pc k start) = 0) (hs : Shape n p x)
    (g : Bool) (y : Bits) (u : ℕ) (small : u ≤ fee n p.length) :
    run h (linked e K) g n y u = none := by
  rw [handoff e K entry hs,Nat.sub_eq_zero_of_le small]
  rfl

theorem verifier_clock (n j d U : ℕ) :
    fee n j + d < U ↔ d < U - fee n j := by omega

/-- Express the strict retry inequality on this input. The numerator
counts every attempted prefix, including the ones that failed. A positive
success mass is a separate obligation, and not a consequence of Shape. -/
theorem retry_clock (M : Machines) (n j : ℕ) (cost : Bits → ℕ) (U : ℚ)
    (normalized : (M.Z n).sum weight = 1)
    (positive : 0 < (M.ok n).sum weight)
    (charge : ∀ z ∈ M.Z n, M.g n z = fee n j + cost z) :
    M.G n < U ↔ (fee n j : ℚ) + (M.Z n).sum (fun z => weight z * (cost z : ℚ))
      < U * (M.ok n).sum weight := by
  rw [Machines.G,div_lt_iff₀ positive]
  have all : (M.Z n).sum (fun z => weight z * (M.g n z : ℚ)) =
      (M.Z n).sum (fun z => weight z * (fee n j : ℚ) + weight z * (cost z : ℚ)) := by
    refine Finset.sum_congr rfl ?_
    intro z hz
    rw [charge z hz,Nat.cast_add,mul_add]
  rw [all,Finset.sum_add_distrib,← Finset.sum_mul,normalized,one_mul]

/-- Allocate once per kernel, not per width, certificate, shape or leaf. -/
theorem program (K : Code k) :
    ∃ h : ℕ, ∃ P : Code h, ∀ n : ℕ,
      (∀ p x, Shape n p x → ∀ (g : Bool) (y : Bits) (u : ℕ),
        run h P g n y u = evolve K g (u-fee n p.length) 0 [] y [] (frame p) []) ∧
      ((¬∃ p x, Shape n p x) → ∃ d, 1 ≤ d ∧ d ≤ 9*n.size+7 ∧
        ∀ (g : Bool) (y : Bits) (u : ℕ),
          run h P g n y u =
            if d ≤ u then (if g && !y.isEmpty then none else some (false,[])) else none) := by
  obtain ⟨h,e,entry⟩ := allocation k
  exact ⟨h,linked e K,fun _ => ⟨fun _ _ sh => handoff e K entry sh,missed e K entry⟩⟩

end BitRace.Replay.ProbeCold
