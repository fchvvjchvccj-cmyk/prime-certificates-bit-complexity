import BitRace.Replay.StretchPairedTurn

/-!
First arithmetic pass on every large unit input. Each three-bit row on B
is converted to seven bits on A. Four bits of persistent state suffice
for the two conditional modulus reductions and the two adjacent exponents.
The high bit of n+1 is retained even when n is a string of ones.
Both raw words remain present; the canonical words are selected by two
final borrows, without division and without another pass. This is a
length-changing transducer, not an equal-width column round trip.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Bank

open Replay Intake Turn

variable {Q : Type} {n : ℕ}

structure Debt where
  a : Bool
  b : Bool
  lo : Bool
  hi : Bool
  deriving Fintype

structure Cell where
  x : Bool
  s : Bool
  u : Bool
  ds : Bool
  du : Bool
  lo : Bool
  hi : Bool

instance : Fintype Cell := Fintype.ofEquiv ((Bool × Bool × Bool) × Debt)
  ⟨fun p => ⟨p.1.1,p.1.2.1,p.1.2.2,p.2.a,p.2.b,p.2.lo,p.2.hi⟩,
   fun v => ((v.x,v.s,v.u),⟨v.ds,v.du,v.lo,v.hi⟩),fun _ => rfl,fun _ => rfl⟩

def delta (x y t : Bool) := ((x != y) != t)
def loan (x y t : Bool) := decide (x.toNat < y.toNat+t.toNat)

theorem columnSub (x y t : Bool) :
    (delta x y t).toNat+y.toNat+t.toNat = x.toNat+2*(loan x y t).toNat := by
  cases x <;> cases y <;> cases t <;> decide

theorem columnAdd (x t : Bool) :
    (x != t).toNat+2*(x && t).toNat = x.toNat+t.toNat := by
  cases x <;> cases t <;> decide

theorem spliceSub {f g m k : ℕ} {e : Bool} (x y t : Bool)
    (h : f+m+(loan x y t).toNat = g+k*e.toNat) :
    Nat.bit (delta x y t) f+Nat.bit y m+t.toNat = Nat.bit x g+2*k*e.toNat := by
  have := columnSub x y t
  rw [Nat.bit_val,Nat.bit_val,Nat.bit_val,mul_assoc 2 k]
  omega

theorem spliceAdd {f g k : ℕ} {e : Bool} (x t : Bool)
    (h : f+k*e.toNat = g+(x && t).toNat) :
    Nat.bit (x != t) f+2*k*e.toNat = Nat.bit x g+t.toNat := by
  have := columnAdd x t
  rw [Nat.bit_val,Nat.bit_val,mul_assoc 2 k]
  omega

def init : Debt := ⟨false,false,true,true⟩

def update (r : Debt) (x s u : Bool) : Debt :=
  ⟨loan s x r.a,loan u x r.b,loan x false r.lo,x && r.hi⟩

def emitCell (r : Debt) (x s u : Bool) : Cell :=
  ⟨x,s,u,delta s x r.a,delta u x r.b,delta x false r.lo,x != r.hi⟩

def digits (f : Cell → Bool) : List Cell → ℕ
  | [] => 0
  | t::ts => Nat.bit (f t) (digits f ts)

theorem fits (f : Cell → Bool) (cs : List Cell) : digits f cs < 2^cs.length := by
  induction cs with
  | nil => exact Nat.zero_lt_one
  | cons c cs ih =>
    rw [digits,Nat.bit_val,List.length_cons,pow_succ']
    have h : (f c).toNat ≤ 1 := by cases f c <;> decide
    omega

def transform : Debt → Bits → Bits → Debt × List Cell
  | r,x::xs,c::d::z =>
    let a := transform (update r x c d) xs z
    (a.1,emitCell r x c d::a.2)
  | r,_,_ => (r,[])

structure Balance (r : Debt) (x z : Bits) (s : Debt) (cs : List Cell) : Prop where
  width : cs.length=x.length
  input : digits Cell.x cs=readNum x
  left : digits Cell.s cs=(parts z).1
  right : digits Cell.u cs=(parts z).2
  subA : digits Cell.ds cs+readNum x+r.a.toNat = (parts z).1+2^x.length*s.a.toNat
  subB : digits Cell.du cs+readNum x+r.b.toNat = (parts z).2+2^x.length*s.b.toNat
  down : digits Cell.lo cs+r.lo.toNat = readNum x+2^x.length*s.lo.toNat
  up : digits Cell.hi cs+2^x.length*s.hi.toNat = readNum x+r.hi.toNat

theorem balance (r : Debt) (x z : Bits) (h : z.length=2*x.length) :
    Balance r x z (transform r x z).1 (transform r x z).2 := by
  induction x generalizing z r with
  | nil =>
    have e : z=[] := List.length_eq_zero_iff.mp (by simpa using h)
    subst z
    constructor <;> simp [transform,digits,parts,readNum]
  | cons t x ih =>
    rcases z with _|⟨c,_|⟨d,z⟩⟩
    · simp only [List.length_nil,List.length_cons] at h
      omega
    · simp only [List.length_cons,List.length_nil] at h
      omega
    simp only [List.length_cons] at h
    have e := ih (update r t c d) z (by omega)
    rw [transform]
    constructor
    · exact congrArg Nat.succ e.width
    · exact congrArg (Nat.bit t) e.input
    · exact congrArg (Nat.bit c) e.left
    · exact congrArg (Nat.bit d) e.right
    · rw [List.length_cons,pow_succ']
      exact spliceSub c t r.a e.subA
    · rw [List.length_cons,pow_succ']
      exact spliceSub d t r.b e.subB
    · rw [List.length_cons,pow_succ']
      exact spliceSub (m := 0) t false r.lo e.down
    · rw [List.length_cons,pow_succ']
      exact spliceAdd t r.hi e.up

theorem choose {a b k : ℕ} {v : Bool}
    (ha : a < k) (hb : b < k) (scale : k ≤ 2*n)
    (eq : b+n = a+k*v.toNat) : (if v then a else b) = a % n := by
  cases v
  · simp only [Bool.toNat_false,mul_zero,add_zero] at eq
    change b = a % n
    rw [← eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · simp only [Bool.toNat_true,mul_one] at eq
    exact (Nat.mod_eq_of_lt (show a < n by omega)).symm

def selected (s : Debt) (cs : List Cell) :=
  (if s.a then digits Cell.s cs else digits Cell.ds cs,
   if s.b then digits Cell.u cs else digits Cell.du cs)

structure Layout (n : ℕ) (z : Bits) (s : Debt) (cs : List Cell) : Prop where
  rows : cs.length=n.size
  input : digits Cell.x cs=n
  raw : (digits Cell.s cs,digits Cell.u cs)=parts z
  residues : selected s cs=((parts z).1 % n,(parts z).2 % n)
  low : s.lo=false ∧ digits Cell.lo cs=n-1
  high : digits Cell.hi cs+2^n.size*s.hi.toNat=n+1

theorem normalized (pos : 0<n) (z : Bits) (h : z.length=2*n.size) :
    Layout n z (transform init n.bits z).1 (transform init n.bits z).2 := by
  obtain ⟨w,i,l,r,a,b,d,e⟩ := balance init n.bits z (by rw [Nat.size_eq_bits_len,h])
  simp only [Nat.size_eq_bits_len,restore,init,Bool.toNat_false,Bool.toNat_true,
    add_zero] at w i a b d e
  have sc : 2^n.size ≤ 2*n := by
    have sz := Nat.size_pos.mpr pos
    calc
      _ = 2^(n.size-1+1) := by rw [Nat.sub_add_cancel sz]
      _ = 2*2^(n.size-1) := by rw [pow_succ']
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_size.mp (by omega))
  have bound (f : Cell → Bool) : digits f (transform init n.bits z).2 < 2^n.size :=
    (fits _ _).trans_eq (congrArg (fun j : ℕ => 2^j) w)
  have al := bound Cell.s
  have ar := bound Cell.u
  rw [l] at al
  rw [r] at ar
  refine ⟨w,i,Prod.ext l r,?_,?_,e⟩
  · unfold selected
    rw [l,r]
    exact Prod.ext (choose al (bound Cell.ds) sc a) (choose ar (bound Cell.du) sc b)
  · have dl := bound Cell.lo
    cases hv : (transform init n.bits z).1.lo
    · change digits Cell.lo (transform init n.bits z).2+1 =
        n+2^n.size*(transform init n.bits z).1.lo.toNat at d
      rw [hv,Bool.toNat_false,mul_zero] at d
      exact ⟨rfl,by omega⟩
    · change digits Cell.lo (transform init n.bits z).2+1 =
        n+2^n.size*(transform init n.bits z).1.lo.toNat at d
      rw [hv,Bool.toNat_true,mul_one] at d
      omega

def packet (c : Cell) : Bits := [c.hi,c.lo,c.du,c.ds,c.u,c.s,c.x]

def store : List Cell → Bits → Bits
  | [],a => a
  | c::cs,a => store cs (packet c ++ a)

theorem space (cs : List Cell) (a : Bits) : (store cs a).length = a.length+7*cs.length := by
  induction cs generalizing a with
  | nil => simp [store]
  | cons c cs ih =>
    rw [store,ih,List.length_append,show (packet c).length=7 from rfl,List.length_cons]
    omega

inductive Slot (Q : Type)
  | first (r : Debt)
  | second (r : Debt) (x : Bool)
  | third (r : Debt) (x c : Bool)
  | write (r : Debt) (v : Cell) (i : Fin 7)
  | fail
  | done (s : Debt) (q : Q)
  deriving Fintype

abbrev Continuation (Q : Type) := Debt → Q → Cmd (Desk (Next (Slot Q)))

def wire (k : Slot Q) := enter (back k)

def getX (q : Q) (r : Debt) : Option Bool → Desk (Next (Slot Q))
  | none => wire (.done r q)
  | some x => wire (.second r x)

def getS (r : Debt) (x : Bool) : Option Bool → Desk (Next (Slot Q))
  | none => wire .fail
  | some c => wire (.third r x c)

def getU (r : Debt) (x c : Bool) : Option Bool → Desk (Next (Slot Q))
  | none => wire .fail
  | some d => wire (.write (update r x c d) (emitCell r x c d) 0)

def selectBit (t : Cell) (i : Fin 7) : Bool :=
  match i.val with
  | 0 => t.x
  | 1 => t.s
  | 2 => t.u
  | 3 => t.ds
  | 4 => t.du
  | 5 => t.lo
  | _ => t.hi

def advancePC (r : Debt) (v : Cell) (i : Fin 7) : Slot Q :=
  if h : i.val+1 < 7 then .write r v ⟨i.val+1,h⟩ else .first r

def machine (q : Q) (K : Continuation Q) : Backend (Slot Q)
  | .first r => .getB (getX q r)
  | .second r x => .getB (getS r x)
  | .third r x c => .getB (getU r x c)
  | .write s v i => .putA (selectBit v i) (wire (advancePC s v i))
  | .fail => .halt false
  | .done s k => K s k

def linked (q : Q) (K : Continuation Q) := full (.first init) (machine q K)

theorem addresses [Fintype Q] :
    ∃ k : ℕ, ∃ e : Addr (Desk (Next (Slot Q))) ≃ Fin (k+1), e (active (rd none)) = 0 :=
  Turn.addresses

theorem emitSeven (q : Q) (K : Continuation Q) (s : Debt) (v : Cell)
    (a b : Bits) (w : ℕ) (y : Bool)
    (cont : Runs (linked q K) (wire (.first s)) [] (packet v ++ a) b (wait w y)) :
    Runs (linked q K) (wire (.write s v 0)) [] a b (wait (w+7) y) := by
  refine Runs.putA (bit := v.x) (q := wire (.write s v 1)) rfl ?_
  refine Runs.putA (bit := v.s) (q := wire (.write s v 2)) rfl ?_
  refine Runs.putA (bit := v.u) (q := wire (.write s v 3)) rfl ?_
  refine Runs.putA (bit := v.ds) (q := wire (.write s v 4)) rfl ?_
  refine Runs.putA (bit := v.du) (q := wire (.write s v 5)) rfl ?_
  refine Runs.putA (bit := v.lo) (q := wire (.write s v 6)) rfl ?_
  exact Runs.putA (bit := v.hi) (q := wire (.first s)) rfl cont

theorem consume (q : Q) (K : Continuation Q) (r : Debt) (x c d : Bool)
    (a b : Bits) (w : ℕ) (y : Bool)
    (cont : Runs (linked q K) (wire (.first (update r x c d)))
      [] (packet (emitCell r x c d) ++ a) b (wait w y)) :
    Runs (linked q K) (wire (.first r)) [] a (x::c::d::b) (wait (w+10) y) := by
  refine Runs.getB (j := getX q r) rfl ?_
  refine Runs.getB (j := getS r x) rfl ?_
  refine Runs.getB (j := getU r x c) rfl ?_
  exact emitSeven q K (update r x c d) (emitCell r x c d) a b w y cont

theorem sweep (q : Q) (K : Continuation Q) (r : Debt) (x z a : Bits)
    (w : ℕ) (y : Bool) (h : z.length=2*x.length)
    (cont : Runs (linked q K) (wire (.done (transform r x z).1 q))
      [] (store (transform r x z).2 a) [] (wait w y)) :
    Runs (linked q K) (wire (.first r)) [] a (woven x z) (wait (w+(10*x.length+1)) y) := by
  induction x generalizing r z a with
  | nil =>
    have e : z=[] := List.length_eq_zero_iff.mp (by simpa using h)
    subst z
    exact Runs.getB (j := getX q r) rfl cont
  | cons t x ih =>
    rcases z with _|⟨c,_|⟨d,z⟩⟩
    · simp only [List.length_nil,List.length_cons] at h
      omega
    · simp only [List.length_cons,List.length_nil] at h
      omega
    simp only [List.length_cons] at h
    rw [woven,show w+(10*(t::x).length+1) = w+(10*x.length+1)+10 by
      rw [List.length_cons]; omega]
    apply consume
    exact ih (update r t c d) z (packet (emitCell r t c d) ++ a) (by omega) cont

theorem physical (q : Q) (K : Continuation Q) (pos : 0 < n)
    (z : Bits) (h : z.length=2*n.size) :
    ∃ (s : Debt) (cs : List Cell), Layout n z s cs ∧ (store cs []).length=7*n.size ∧
      ∀ (w : ℕ) (y : Bool),
        Runs (linked q K) (wire (.done s q)) [] (store cs []) [] (wait w y) →
        Runs (linked q K) (wire (.first init)) [] [] (woven n.bits z)
          (wait (w+(10*n.size+1)) y) := by
  have e := normalized pos z h
  refine ⟨_,_,e,?_,?_⟩
  · rw [space,e.rows,List.length_nil,zero_add]
  · intro w y cont
    have actual := sweep q K init n.bits z [] w y (by rw [Nat.size_eq_bits_len,h]) cont
    rw [Nat.size_eq_bits_len] at actual
    exact actual

def load (n : ℕ) (work : Bits → ℕ) := charge n (fun z => work z+(10*n.size+1))

theorem connect (q : Q) (K : Continuation Q) (ok : Eligible n) (work : Bits → ℕ)
    (service : ∀ (z : Bits) (s : Debt) (cs : List Cell), z.length=2*n.size →
      Layout n z s cs → Runs (linked q K) (wire (.done s q))
        [] (store cs []) [] (wait (work z) (test n z))) :
    Runs (linked q K) (rd none) n.bits [] [] (Intake.trace n (load n work)) := by
  apply port (.first init) (machine q K) ok (fun z => work z+(10*n.size+1))
  intro z h
  obtain ⟨s,cs,desc,_,prefixRun⟩ := physical q K (show 0 < n from
    lt_of_lt_of_le (by decide : 0 < 1296) ok.1) z h
  exact prefixRun _ _ (service z s cs h desc)

theorem generator (work : Bits → ℕ) {z : Bits}
    (h : z ∈ (Intake.trace n (load n work)).leaves) :
    (Intake.trace n (load n work)).time z + z.length = work z+(24*n.size+4) := by
  have a := generatorTime (n := n) (fun t => work t+(10*n.size+1)) h
  unfold load
  omega

theorem verifier (work : Bits → ℕ) (c : Bits) {limit : ℕ}
    (cap : ∀ z : Bits, z.length=2*n.size → work z ≤ limit) :
    (Intake.trace n (load n work)).time c + 1 ≤ limit+22*n.size+5 := by
  have a := verSteps (n := n) (load n work) c (limit := limit+16*n.size+2) (by
    intro z h
    change work z + (10*n.size+1)+(6*n.size+1) ≤ limit+16*n.size+2
    have := cap z h
    omega)
  omega

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Bank
