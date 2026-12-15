import BitRace.Replay.ProbeArithmetic

/-!
One paid pass from the E3 handoff into a real continuation.  A controller
is fixed before n.  It reads each high-first B column with four op6 and
writes one fixed-width low-first record with precisely w+1 op3.  The final
op6 reads empty B and dispatches directly to either entry of the SAME K.
The false entry can be a fallback; it need not halt, let alone assert that
n is composite.  A partial column is unreachable after a valid cold parse.
The outside-of-domain response is still that of the local cold program.

The layout function, finite register update, and branch predicate are
part of a finite table, not access to unbounded input.  The result keeps
all secondary input, the empty output and the exact remaining fuel.
Sorting the expanded tagged records, arithmetic, and final checks are
separate work, not covered by this pass.
-/
namespace BitRace.Replay.ProbeCold.PaidRows

open Arithmetic

abbrev Cell := Bool × Bool × Bool × Bool

structure Format (S : Type) (w : ℕ) where
  seed : S
  update : S → Cell → S
  choose : S → Bool
  record : S → Cell → Bits
  width : ∀ q r, (record q r).length = w+1

variable {S : Type} {w k h : ℕ}

abbrev Phase (w : ℕ) :=
  Unit ⊕ (Bool ⊕ (Pair ⊕ (Tri ⊕ (Cell × Fin (w+1)))))
abbrev Addr (S : Type) (w k : ℕ) := (S × Phase w) ⊕ Fin (k+1)

def beginRow : Phase w := .inl ()
def waitU (v : Bool) : Phase w := .inr (.inl v)
def waitB (v u : Bool) : Phase w := .inr (.inr (.inl (v,u)))
def waitA (v u b : Bool) : Phase w := .inr (.inr (.inr (.inl (v,u,b))))
def sendBit (r : Cell) (i : Fin (w+1)) : Phase w :=
  .inr (.inr (.inr (.inr (r,i))))

def emission : Phase w → Option (Cell × Fin (w+1))
  | .inr (.inr (.inr (.inr v))) => some v
  | _ => none

theorem state_count (S : Type) [Fintype S] (w k : ℕ) :
    Fintype.card (Addr S w k) = Fintype.card S * (15+16*(w+1)) + (k+1) := by
  simp only [Addr,Phase,Pair,Tri,Cell,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_bool,Fintype.card_unit,Fintype.card_fin]
  ring

variable (F : Format S w) (go : Bool → Fin (k+1))

def dest (q : S) : Phase w → Option Bool → Addr S w k
  | .inl _, none => .inr (go (F.choose q))
  | .inl _, some v => .inl (q,waitU v)
  | .inr (.inl v), some u => .inl (q,waitB v u)
  | .inr (.inr (.inl (v,u))), some b => .inl (q,waitA v u b)
  | .inr (.inr (.inr (.inl (v,u,b)))), some a =>
    .inl (q,sendBit (a,b,u,v) ⟨w,Nat.lt_succ_self _⟩)
  | _,_ => .inr (go false)

def following (q : S) (r : Cell) : Fin (w+1) → S × Phase w
  | ⟨0,_⟩ => (F.update q r,beginRow)
  | ⟨i+1,hi⟩ => (q,sendBit r ⟨i,Nat.lt_trans (Nat.lt_succ_self _) hi⟩)

def digitAt (q : S) (r : Cell) (i : Fin (w+1)) : Bool :=
  (F.record q r)[i.val]'(by rw [F.width]; exact i.isLt)

theorem allocate [Fintype S] (k : ℕ) :
    ∃ h : ℕ, ∃ e : Addr S w k ≃ Fin (h+1), e (.inl (F.seed,beginRow)) = 0 := by
  classical
  let h := Fintype.card (Addr S w k) - 1
  have hp : 0 < Fintype.card (Addr S w k) :=
    Fintype.card_pos_iff.mpr ⟨.inr 0⟩
  let e : Addr S w k ≃ Fin (h+1) := Fintype.equivFinOfCardEq (by unfold h; omega)
  exact ⟨h,e.trans (Equiv.swap (e (.inl (F.seed,beginRow))) 0),by simp⟩

variable (e : Addr S w k ≃ Fin (h+1)) (K : Code k)

def native : Addr S w k → Instr h
  | .inr i => ((K i).1,(K i).2.1,fun d => e (.inr ((K i).2.2 d)))
  | .inl (q,s) =>
    match emission s with
    | none => (6,false,fun d => e (dest F go q s d))
    | some (r,i) => (3,digitAt F q r i,fun _ => e (.inl (following F q r i)))

def table : Code h := fun i => native F go e K (e.symm i)

theorem lookup (s : Addr S w k) : table F go e K (e s) = native F go e K s := by
  simp [table]

/-- The two addresses are genuine K counters, even if the first instruction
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

def view (s : Addr S w k) (u : ℕ) (a b : Bits) :=
  evolve (table F go e K) g u (e s) [] y a b []

theorem read_one (q : S) (s : Phase w) (free : emission s = none) (u : ℕ) (a b : Bits) :
    view F go e K g y (.inl (q,s)) u a b =
    view F go e K g y (dest F go q s b.head?) (u-1) a b.tail := by
  cases u with
  | zero => rfl
  | succ u =>
    unfold view
    rewrite [step,lookup,native,free]
    rfl

theorem push_one (q : S) (r : Cell) (i : Fin (w+1)) (u : ℕ) (a b : Bits) :
    view F go e K g y (.inl (q,sendBit r i)) u a b =
    view F go e K g y (.inl (following F q r i)) (u-1) (digitAt F q r i::a) b := by
  cases u with
  | zero => rfl
  | succ u =>
    unfold view
    rewrite [step,lookup]
    rfl

theorem emit (q : S) (r : Cell) (i : ℕ) (hi : i<w+1) (u : ℕ) (a b : Bits) :
    view F go e K g y (.inl (q,sendBit r ⟨i,hi⟩)) u a b =
    view F go e K g y (.inl (F.update q r,beginRow)) (u-(i+1))
      ((F.record q r).take (i+1) ++ a) b := by
  induction i generalizing u a with
  | zero =>
    have ok : 0 < (F.record q r).length := by rw [F.width]; exact hi
    rewrite [push_one,List.take_succ_eq_append_getElem ok]
    rfl
  | succ i ih =>
    have lt : i<w+1 := Nat.lt_trans (Nat.lt_succ_self _) hi
    have ok : i+1 < (F.record q r).length := by rw [F.width]; exact hi
    rw [push_one,List.take_succ_eq_append_getElem ok,List.append_assoc]
    change view F go e K g y (.inl (q,sendBit r ⟨i,lt⟩)) (u-1)
      (digitAt F q r ⟨i+1,hi⟩::a) b = _
    rewrite [ih lt,Nat.sub_sub,show 1+(i+1)=i+1+1 by omega]
    rfl

theorem column (q : S) (l m t v : Bool) (u : ℕ) (a b : Bits) :
    view F go e K g y (.inl (q,beginRow)) u a (v::t::m::l::b) =
    view F go e K g y (.inl (F.update q (l,m,t,v),beginRow)) (u-((w+1)+4))
      (F.record q (l,m,t,v) ++ a) b := by
  rw [read_one F go e K g y q beginRow rfl]
  change view F go e K g y (.inl (q,waitU v)) (u-1) a (t::m::l::b) = _
  rw [read_one F go e K g y q (waitU v) rfl]
  change view F go e K g y (.inl (q,waitB v t)) (u-1-1) a (m::l::b) = _
  rw [read_one F go e K g y q (waitB v t) rfl]
  change view F go e K g y (.inl (q,waitA v t m)) (u-1-1-1) a (l::b) = _
  rw [read_one F go e K g y q (waitA v t m) rfl]
  let r : Cell := (l,m,t,v)
  change view F go e K g y (.inl (q,sendBit r ⟨w,Nat.lt_succ_self w⟩))
    (u-1-1-1-1) a b = _
  rw [emit,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,Nat.sub_sub,
    show 1+(1+(1+(1+(w+1))))=w+1+4 by omega]
  rw [List.take_of_length_le (Nat.le_of_eq (F.width q r))]

def cell (c : Bool) (r : Tri) : Cell := (r.1,r.2.1,r.2.2,upper c r)

def finish : Bool → List Tri → S
  | _,[] => F.seed
  | c,r::rs => F.update (finish (debt c r) rs) (cell c r)

def packed : Bool → List Tri → Bits
  | _,[] => []
  | c,r::rs => F.record (finish F (debt c r) rs) (cell c r) ++ packed (debt c r) rs

theorem packed_len (c : Bool) (rs : List Tri) :
    (packed F c rs).length = (w+1)*rs.length := by
  induction rs generalizing c with
  | nil => simp [packed]
  | cons r rs ih =>
    rw [packed,List.length_append,F.width,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- The cursor may have untouched suffixes on either stack.  It stops
before reading the suffix, not when a bit in the suffix looks like a tag. -/
theorem transfer (c : Bool) (rs : List Tri) (u : ℕ) (a b : Bits) :
    view F go e K g y (.inl (F.seed,beginRow)) u a ((quad c rs).reverse ++ b) =
    view F go e K g y (.inl (finish F c rs,beginRow)) (u-((w+1)+4)*rs.length)
      (packed F c rs ++ a) b := by
  induction rs generalizing c b with
  | nil => simp [quad,finish,packed]
  | cons r rs ih =>
    have rev : (quad c (r::rs)).reverse ++ b = (quad (debt c r) rs).reverse ++
        (upper c r::r.2.2::r.2.1::r.1::b) := by
      simp [quad,List.reverse_cons,List.append_assoc]
    rewrite [rev,ih,column,packed,finish,Nat.sub_sub,List.length_cons,Nat.mul_succ,
      List.append_assoc]
    rfl

theorem empty_read (q : S) (u : ℕ) (a : Bits) :
    view F go e K g y (.inl (q,beginRow)) u a [] =
    evolve K g (u-1) (go (F.choose q)) [] y a [] [] := by
  rw [read_one F go e K g y q beginRow rfl]
  exact inside F go e K g (u-1) (go (F.choose q)) [] y a [] []

def tapeA (p : List Pair) := packed F (fields p).2.debt (fields p).1
def route (p : List Pair) := F.choose (finish F (fields p).2.debt (fields p).1)
def charge (w j : ℕ) := ((w+1)+4)*j+1

theorem len (p : List Pair) : (tapeA F p).length = (w+1)*p.length := by
  rw [tapeA,packed_len]
  unfold fields
  rw [rows_length]

theorem enter (entry : e (.inl (F.seed,beginRow)) = 0) (p : List Pair) (u : ℕ) :
    evolve (table F go e K) g u 0 [] y [] (frame p) [] =
    evolve K g (u-charge w p.length) (go (route F p)) [] y (tapeA F p) [] [] := by
  have eq := transfer F go e K g y (fields p).2.debt (fields p).1 u [] []
  have l : (fields p).1.length = p.length := rows_length _ _
  rw [List.append_nil,List.append_nil,l,empty_read,Nat.sub_sub] at eq
  rw [← entry]
  exact eq

/-- One program for all bitlengths, both modes, both exits, all secondary
inputs and every fuel value, including just before the continuation. -/
theorem schedule [Fintype S] :
    ∃ h : ℕ, ∃ P : Code h, ∀ n : ℕ,
      (∀ j Q, Domain n j Q → ∃ p x, Shape n p x ∧ p.length=j ∧
        dataQ (frame p)=Q ∧ (tapeA F p).length=(w+1)*j ∧
        ∀ (mode : Bool) (extra : Bits) (u : ℕ),
          run h P mode n extra u =
          evolve K mode (u-(fee n j+charge w j)) (go (route F p))
            [] extra (tapeA F p) [] []) ∧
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
    refine ⟨p,x,shape,hj,(decoded_frame shape).trans hq,?_,?_⟩
    · rw [len,hj]
    · intro mode extra u
      rw [(main n).1 p x shape,enter F go e₁ K mode extra entry,hj,Nat.sub_sub]
  · intro miss
    apply (main n).2
    rintro ⟨p,x,shape⟩
    exact miss ⟨p.length,decoded p,forward shape⟩

/-! Two actual tables. None is the top marker for the first physical
column. Thereafter the finite state is a parity bit and a residue mod 3.
The branch vetoes an impossible zero test, not a global prime decision. -/

abbrev Mark := Option (Bool × Fin 3)
def seen (q : Mark) := q.getD (false,0)
def tick (q : Mark) (r : Cell) : Mark :=
  some (!(seen q).1,⟨(2*(seen q).2.val+r.1.toNat+2*r.2.1.toNat)%3,
    Nat.mod_lt _ (by decide)⟩)
def permit (q : Mark) : Bool := (seen q).1 && decide ((seen q).2.val ≠ 2)

structure Print (w : ℕ) where
  record : Mark → Cell → Bits
  width : ∀ q r, (record q r).length = w+1

def gear (M : Print w) : Format Mark w := ⟨none,tick,permit,M.record,M.width⟩

def plain : Print 3 :=
  ⟨fun _ r => [r.1,r.2.1,r.2.2.1,r.2.2.2],by intros; rfl⟩

/-- Four 8-bit records for a subsequent tagged stable permutation, before
sorting. The top marker occurs only on tag 3 of the highest column. -/
def expanded : Print 31 :=
  ⟨fun q r =>
    [false,false,false,false, true,false,true,r.1,
     false,false,true,false, !r.1,false,false,r.2.1,
     false,true,false,false, r.2.2.1,false,false,false,
     false,true,true,q.isNone, r.2.2.2,false,false,false],
   by intros; rfl⟩

theorem raw_layout (c : Bool) (rs : List Tri) :
    packed (gear plain) c rs = quad c rs := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    rewrite [packed,ih]
    rfl

theorem raw_tape (p : List Pair) :
    tapeA (gear plain) p = (frame p).reverse := by
  rw [tapeA,raw_layout,frame,List.reverse_reverse]

theorem top_once (M : Print w) (c : Bool) (rs : List Tri) :
    (finish (gear M) c rs).isNone = true ↔ rs = [] := by
  cases rs with
  | nil => exact iff_of_true rfl rfl
  | cons r rs => exact iff_of_false (by change ¬(false=true); decide) (by simp)

theorem concrete_slots (k : ℕ) :
    Fintype.card (Addr Mark 3 k) = 553+(k+1) ∧
    Fintype.card (Addr Mark 31 k) = 3689+(k+1) := by
  rw [state_count,state_count]
  have h : Fintype.card Mark = 7 := by
    simp only [Mark,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  rw [h]
  exact ⟨rfl,rfl⟩

theorem concrete_charges (j : ℕ) :
    charge 3 j = 8*j+1 ∧ charge 31 j = 36*j+1 := ⟨rfl,rfl⟩

theorem register (M : Print w) (c : Bool) (rs : List Tri) :
    ((seen (finish (gear M) c rs)).1 = true ↔ rs.length%2 = 1) ∧
    (seen (finish (gear M) c rs)).2.val =
      (val (rs.map Prod.fst)+2*sec rs)%3 := by
  induction rs generalizing c with
  | nil =>
    change (false=true ↔ (0:ℕ)%2=1) ∧ (0:ℕ)=0
    decide
  | cons r rs ih =>
    obtain ⟨odd,digit⟩ := ih (debt c r)
    let m := seen (finish (gear M) (debt c r) rs)
    have s : sec (r::rs) = 2*sec rs+r.2.1.toNat := rfl
    rw [List.length_cons,List.map_cons,val,s]
    change ((!m.1) = true ↔ (rs.length+1)%2=1) ∧
      (2*m.2.val+r.1.toNat+2*r.2.1.toNat)%3 = _
    change (m.1=true ↔ _) at odd
    change m.2.val = _ at digit
    constructor
    · cases h : m.1 with
      | false =>
        have neq : rs.length%2 ≠ 1 := by
          intro yes
          have bad := odd.mpr yes
          rw [h] at bad
          contradiction
        exact iff_of_true rfl (by omega)
      | true =>
        have eq := odd.mp h
        exact iff_of_false (by decide) (by omega)
    · rw [digit]
      omega

theorem veto (M : Print w) (p : List Pair) :
    route (gear M) p=true ↔ p.length%2=1 ∧ (lo p + 2*hi p)%3 ≠ 2 := by
  let rs := (fields p).1
  have l : rs.length = p.length := rows_length _ _
  have hd : rs.map Prod.fst = p.map Prod.fst := (first_third p _).1
  obtain ⟨odd,digit⟩ := register M (fields p).2.debt rs
  rw [l] at odd
  rw [hd] at digit
  change permit (finish (gear M) (fields p).2.debt rs) = true ↔ _
  rewrite [permit,Bool.and_eq_true,decide_eq_true_eq,odd,digit]
  rfl

theorem power_three (j : ℕ) : 2^j%3 = if j%2=1 then 2 else 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split <;> split <;> omega

theorem veto_iff (M : Print w) {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    route (gear M) p=true ↔ (2^p.length-1)%3≠0 ∧ n%3≠0 := by
  rw [veto]
  have big := (radix_size sh.big).1
  have pow := power_three p.length
  by_cases odd : p.length%2=1
  · rw [ite_eq_left odd] at pow
    have sub : (2^p.length-1)%3=1 := by omega
    have modq : decoded p%3=(lo p+2*hi p)%3 := by
      rw [decoded,Nat.add_mod,Nat.mul_mod,pow]
      omega
    have eq : (n+1)%3=(2^p.length*(2^p.length-1)*decoded p)%3 :=
      congrArg (fun z : ℕ => z%3) (forward sh).eq
    rw [Nat.mul_mod,Nat.mul_mod (2^p.length) (2^p.length-1) 3,pow,sub,modq] at eq
    omega
  · rw [ite_eq_right odd] at pow
    omega

/-! A local necessity statement for integer trace recurrences. This does
not implement either trace gate, the nonzero readout or their converse.
The assumption is on the two zero indices after mathematical composition.
No primality or squarefreeness hypothesis is used. -/

def pairOK (x a b : ℤ) : Prop :=
  a%3 ≠ 0 ∧ (x%3 ≠ 0 → a%3 = 2 ∧ b%3 = x%3)

theorem stride {x a b : ℤ} (h : pairOK x a b) :
    pairOK x (x*b-a) (x*(x*b-a)-b) := by
  have first : (x*b-a)%3 = ((x%3)*(b%3)%3-a%3)%3 := by
    rw [Int.sub_emod,Int.mul_emod]
  have second : (x*(x*b-a)-b)%3 = ((x%3)*((x*b-a)%3)%3-b%3)%3 := by
    rw [Int.sub_emod,Int.mul_emod]
  obtain ⟨ne,fixed⟩ := h
  rw [pairOK,second,first]
  by_cases zero : x%3=0
  · rw [zero,zero_mul]
    omega
  · obtain ⟨aa,bb⟩ := fixed zero
    rw [aa,bb]
    have cases3 : x%3=1 ∨ x%3=2 := by omega
    rcases cases3 with one | two
    · rewrite [one]
      decide
    · rewrite [two]
      decide

structure Trace (t : ℤ) (d : ℕ → ℤ) : Prop where
  zero : d 0 = 2
  one : d 1 = t
  next : ∀ i, d (i+2) = t*d (i+1) - d i

theorem even_pair {t : ℤ} {d : ℕ → ℤ} (hd : Trace t d) (i : ℕ) :
    pairOK t (d (2*i)) (d (2*i+1)) := by
  induction i with
  | zero =>
    change pairOK t (d 0) (d 1)
    rw [hd.zero,hd.one]
    exact ⟨by decide,fun _ => ⟨by decide,rfl⟩⟩
  | succ i ih =>
    have eq : d (2*i+2+1) = t*d (2*i+2) - d (2*i+1) := hd.next (2*i+1)
    rw [Nat.mul_succ,eq,hd.next (2*i)]
    exact stride ih

theorem no_third {t : ℤ} {d : ℕ → ℤ} (hd : Trace t d) {m a : ℕ} (wide : 8 ∣ a)
    (hit : (m : ℤ) ∣ d (a/4)) : m%3 ≠ 0 := by
  obtain ⟨z,hz⟩ := wide
  rw [show a/4=2*z by omega] at hit
  intro multiple
  have div : (3 : ℤ) ∣ (m : ℤ) :=
    Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero multiple)
  exact (even_pair hd z).1 (Int.emod_eq_zero_of_dvd (dvd_trans div hit))

theorem preserves_zero_tests (M : Print w) {n : ℕ} {p : List Pair} {x : Bits}
    (sh : Shape n p x) {t : ℤ} {d : ℕ → ℤ} (hd : Trace t d)
    (aux : ((2^p.length-1 : ℕ) : ℤ) ∣ d (2^p.length/4))
    (main : (n : ℤ) ∣ d ((n+1)/4)) :
    route (gear M) p = true := by
  have big : 8 ∣ (2:ℕ)^p.length := pow_dvd_pow 2 sh.big
  have pn := (exact_two_part (forward sh)).1
  exact (veto_iff M sh).mpr
    ⟨no_third hd big aux,no_third hd (dvd_trans big pn) main⟩

end BitRace.Replay.ProbeCold.PaidRows
