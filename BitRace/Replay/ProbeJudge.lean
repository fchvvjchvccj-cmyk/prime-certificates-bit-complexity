import BitRace.Replay.ProbeRelay

/-!
A paid terminal test on two actual fourteen-bit-per-row hot tapes.
The first tape contains shifted Y and auxiliary T, and must be restored.
The second tape contains shifted Z and may be consumed. A producer must
establish both value contracts independently; the first tape does not
compute the second one, and neither tape is an untrusted input field.

All lane maps are evaluated high-end first with absorbing loss, followed
by horizontal closure 3,2,1,0. The auxiliary lane 4 has its own zero start.
-/

namespace BitRace.Replay.ProbeCold.Judge

open Bands (radix weight_cons)
open Five (targetBit token)

/-! Canonical shifted Montgomery words. -/

theorem two_trials {x w n : ℤ} (wx : 0≤x ∧ x<n) (ww : 0<w ∧ w<n) :
    x+2*w=n ∨ x+2*w=2*n ↔ n ∣ x+2*w := by
  constructor
  · rintro (h | h)
    · exact ⟨1,by rw [h,mul_one]⟩
    · exact ⟨2,by rw [h,mul_comm]⟩
  · rintro ⟨q,eq⟩
    have pos : 0<n := by omega
    have lo : 0<q := by
      by_contra bad
      have z := Int.mul_le_mul_of_nonneg_left (show q≤0 by omega) pos.le
      rw [Int.mul_zero] at z
      omega
    have hi : q<3 := by
      by_contra bad
      have z := Int.mul_le_mul_of_nonneg_left (show 3≤q by omega) pos.le
      omega
    rcases (show q=1 ∨ q=2 by omega) with rfl|rfl <;> omega

def scale (N m : ℕ) : ℤ := ((2:ℕ)^m % N : ℕ)
def shifted {N : ℕ} (m : ℕ) (d : ZMod N) : ℤ :=
  ((d-2)*(2:ZMod N)^m).val

theorem canonical {N : ℕ} (hn : 1<N) (odd : Odd N) (m : ℕ) (d : ZMod N) :
    0 < scale N m ∧ scale N m < N ∧
    0 ≤ shifted m d ∧ shifted m d < N ∧
    (shifted m d+2*scale N m=(N:ℤ) ∨ shifted m d+2*scale N m=2*(N:ℤ) ↔ d=0) := by
  let : NeZero N := ⟨by omega⟩
  let : Fact (1<N) := ⟨hn⟩
  have hu : IsUnit ((2:ZMod N)^m) := by
    have h := (ZMod.isUnit_iff_coprime 2 N).mpr (Nat.coprime_two_left.mpr odd)
    rw [Nat.cast_ofNat] at h
    exact h.pow _
  have cast : (↑(scale N m) : ZMod N) = (2:ZMod N)^m := by
    rw [scale,Int.cast_natCast,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat]
  have low : 0 < scale N m := by
    have nz : scale N m ≠ 0 := by
      intro eq
      rw [eq,Int.cast_zero] at cast
      exact hu.ne_zero cast.symm
    unfold scale at *
    omega
  have hi : scale N m < N := Int.ofNat_lt.mpr (Nat.mod_lt _ (by omega))
  have sx : 0≤shifted m d := Int.natCast_nonneg _
  have ux : shifted m d < N := Int.ofNat_lt.mpr (ZMod.val_lt _)
  refine ⟨low,hi,sx,ux,?_⟩
  rw [two_trials ⟨sx,ux⟩ ⟨low,hi⟩,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_add,Int.cast_mul,Int.cast_ofNat,cast,shifted,Int.cast_natCast,
    ZMod.natCast_zmod_val,sub_mul,sub_add_cancel]
  exact (show d*(2:ZMod N)^m=0 ↔ d=0 by
    simpa only [zero_mul] using (hu.mul_left_inj (b:=d) (c:=0)))

/-! Finite high-to-low carry tables. -/

abbrev Lane := Fin 5
abbrev Carry := Fin 4
abbrev MapC := Carry → Option Carry
abbrev Book := Bool → Lane → MapC

def clip (r : ℤ) : Option Carry :=
  if h : -2≤r ∧ r≤1 then some ⟨(r+2).toNat,by omega⟩ else none

def moveC (d : ℤ) : Option Carry → Option Carry
  | none => none
  | some c => clip (2*((c.val:ℤ)-2)+d)

theorem absorb {d : ℤ} (bound : -2≤d ∧ d≤3) (r : ℤ) :
    moveC d (clip r) = clip (2*r+d) := by
  by_cases inR : -2≤r ∧ r≤1
  · rw [clip,dite_eq_left inR,moveC]
    congr 1
    change 2*(((r+2).toNat:ℤ)-2)+d=2*r+d
    omega
  · have out : ¬(-2≤2*r+d ∧ 2*r+d≤1) := by omega
    rw [clip,dite_eq_right inR,moveC,clip,dite_eq_right out]

theorem zero_eq (z : ℤ) : clip z=clip 0 ↔ z=0 := by
  constructor
  · intro e
    by_cases inside : -2≤z ∧ z≤1
    · rw [clip,dite_eq_left inside,clip,dite_eq_left (by decide),Option.some.injEq,Fin.mk.injEq] at e
      omega
    · rw [clip,dite_eq_right inside,clip,dite_eq_left (by decide)] at e
      contradiction
  · rintro rfl
    rfl

def tap (r : Bits) (i : ℕ) : Bool := r[i]?.getD false
def hotX (i : Lane) (r : Bits) := tap r (9+i.val)
def hotW (i : Lane) (r : Bits) := tap r (4+i.val)
def hotN (i : Lane) (r : Bits) :=
  match i.val with
  | 1 => !(tap r 0)
  | 2 => tap r 2
  | 3 => tap r 3
  | _ => true

def price (q : Bool) : ℤ := if q then 2 else 1
def digit (q : Bool) (i : Lane) (r : Bits) :=
  ((hotX i r).toNat:ℤ) + 2*(hotW i r).toNat - price q * (hotN i r).toNat

theorem bound_digit (q : Bool) (i : Lane) (r : Bits) :
    -2 ≤ digit q i r ∧ digit q i r ≤ 3 := by
  unfold digit
  generalize hotX i r = a
  generalize hotW i r = w
  generalize hotN i r = n
  cases a <;> cases w <;> cases n <;> cases q <;> decide

def blank : Book := fun _ _ c => some c
def feed (s : Book) (r : Bits) : Book := fun q i c => moveC (digit q i r) (s q i c)
def scan : List Bits → Book
  | [] => blank
  | r::rs => feed (scan rs) r

def act (s : Book) (q : Bool) (i : Lane) (c : Option Carry) : Option Carry :=
  c.bind (s q i)

theorem append_bit (s : Book) (q : Bool) (i : Lane) (r : Bits) (c : Option Carry) :
    act (feed s r) q i c = moveC (digit q i r) (act s q i c) := by
  cases c <;> rfl

abbrev Rail := Lane → Bits → Bool
def chunk (v : Rail) (rs : List Bits) (i : Lane) : ℤ := Bands.weight (rs.map (v i))
def eval (v : Rail) (rs : List Bits) (aux : Bool) : ℤ :=
  if aux then chunk v rs 4 else
    let lane := chunk v rs
    let b := radix rs
    lane 0 + b*(lane 1 + b*(lane 2 + b*lane 3))

theorem one_band (rs : List Bits) (q : Bool) (i : Lane) (r : ℤ) :
    act (scan rs) q i (clip r) =
      clip (radix rs*r + chunk hotX rs i + 2*chunk hotW rs i - price q*chunk hotN rs i) := by
  induction rs with
  | nil =>
    have base : act (scan []) q i (clip r)=clip r := by
      cases clip r <;> rfl
    rw [base]
    change clip r = clip ((2:ℤ)^0*r+0+2*0-price q*0)
    congr 1
    ring
  | cons x xs ih =>
    rw [scan,append_bit,ih,absorb (bound_digit q i x)]
    have radixStep : radix (x::xs)=radix xs*2 := by rw [radix,radix,List.length_cons,pow_succ]
    rw [radixStep]
    simp only [chunk,List.map_cons,weight_cons,digit]
    congr 1
    ring

def close (s : Book) (aux q : Bool) :=
  let next := act s q
  if aux then next 4 (clip 0)
  else next 0 (next 1 (next 2 (next 3 (clip 0))))

theorem close_exact (rs : List Bits) (aux q : Bool) :
    close (scan rs) aux q =
      clip (eval hotX rs aux + 2*eval hotW rs aux - price q*eval hotN rs aux) := by
  cases aux with
  | true =>
    change act (scan rs) q 4 (clip 0) =
      clip (chunk hotX rs 4+2*chunk hotW rs 4-price q*chunk hotN rs 4)
    rw [one_band,mul_zero,zero_add]
  | false =>
    change act (scan rs) q 0 (act (scan rs) q 1 (act (scan rs) q 2
      (act (scan rs) q 3 (clip 0)))) = _
    rw [one_band,one_band,one_band,one_band]
    change clip _ = clip ((chunk hotX rs 0 + radix rs*(chunk hotX rs 1 +
      radix rs*(chunk hotX rs 2 + radix rs*chunk hotX rs 3))) +
      2*(chunk hotW rs 0+radix rs*(chunk hotW rs 1+
      radix rs*(chunk hotW rs 2+radix rs*chunk hotW rs 3))) -
      price q*(chunk hotN rs 0+radix rs*(chunk hotN rs 1+
      radix rs*(chunk hotN rs 2+radix rs*chunk hotN rs 3))))
    congr 1
    ring

def zero (s : Book) (aux : Bool) : Bool :=
  decide (close s aux false=clip 0 ∨ close s aux true=clip 0)

theorem two_cases (rs : List Bits) (aux : Bool) :
    zero (scan rs) aux=true ↔
      eval hotX rs aux + 2*eval hotW rs aux = eval hotN rs aux ∨
      eval hotX rs aux + 2*eval hotW rs aux = 2*eval hotN rs aux := by
  rw [zero,decide_eq_true_eq,close_exact,close_exact,zero_eq,zero_eq,sub_eq_zero,sub_eq_zero]
  simp [price]

/-- Internal postcondition of a paid producer. No permission is given to
populate either hot tape from untrusted words. -/
structure Resident (rs : List Bits) (aux : Bool) {N : ℕ} (m : ℕ) (d : ZMod N) : Prop where
  large : 1<N
  odd : Odd N
  modulus : eval hotN rs aux=(N:ℤ)
  one : eval hotW rs aux=scale N m
  value : eval hotX rs aux=shifted m d

theorem zero_test {rs : List Bits} {aux : Bool} {N m : ℕ} {d : ZMod N}
    (r : Resident rs aux m d) : zero (scan rs) aux=true ↔ d=0 := by
  rw [two_cases,r.modulus,r.one,r.value]
  exact (canonical r.large r.odd m d).2.2.2.2

/-! One real op per edge. Fourteen physical bits are read in reverse
row order. The gate copies every bit to A before the next pop. -/

abbrev Short := {bs : Bits // bs.length < 14}
abbrev Head := Option Book × Short
abbrev Pc (k : ℕ) :=
  (Bool × Head) ⊕ ((Bool × Head) ⊕ (Bool ⊕ ((Bool × Bool) ⊕
    (Fin 32 ⊕ (Bool ⊕ Fin (k+1))))))

def shapeShort (c : Short) : Fin 14 × (Fin 14 → Bool) :=
  (⟨c.val.length,c.property⟩,fun i => tap c.val i.val)

theorem short_inj : Function.Injective shapeShort := by
  intro x y h
  have hl : x.val.length=y.val.length := congrArg (fun z => z.1.val) h
  apply Subtype.ext
  refine List.ext_getElem hl ?_
  intro i hi hj
  have a := congrFun (congrArg Prod.snd h) (⟨i,Nat.lt_trans hi x.property⟩ : Fin 14)
  change (x.val[i]?).getD false=(y.val[i]?).getD false at a
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at a
  exact a

def done (s : Option Book) : Head := (s,⟨[],by decide⟩)
def ingest (h : Head) (d : Bool) : Head :=
  if ok : (d::h.2.val).length<14 then (h.1,⟨d::h.2.val,ok⟩)
  else done (some (feed (h.1.getD blank) (d::h.2.val)))

def test (gate : Bool) (s : Book) :=
  if gate then zero s true && !(zero s false) else zero s false

def flag (gate : Bool) (h : Head) :=
  h.2.val.isEmpty && h.1.isSome && test gate (h.1.getD blank)

def seen : List Bits → Option Book
  | [] => none
  | r::rs => some (scan (r::rs))

theorem get_seen (rs : List Bits) : (seen rs).getD blank=scan rs := by
  cases rs <;> rfl

def tape (rs : List Bits) := rs.flatten.reverse
def width (rs : List Bits) := ∀ r ∈ rs, List.length r=14
def result (gate : Bool) (rs : List Bits) := flag gate (done (seen rs))

theorem on_rows {rs : List Bits} (ne : rs≠[]) (gate : Bool) :
    result gate rs = test gate (scan rs) := by
  cases rs with
  | nil => contradiction
  | cons _ _ => rfl

theorem tape_length {rs : List Bits} (ok : width rs) : rs.flatten.length=14*rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have w := ok r (by simp)
    have t := ih (fun s h => ok s (by simp [h]))
    rw [List.flatten_cons,List.length_append,w,t,List.length_cons,Nat.mul_succ,Nat.add_comm]

variable {k h : ℕ}

def readAt (gate : Bool) (r : Head) : Pc k := .inl (gate,r)
def stash (d : Bool) (r : Head) : Pc k := .inr (.inl (d,r))
def back (b : Bool) : Pc k := .inr (.inr (.inl b))
def pushB (b d : Bool) : Pc k := .inr (.inr (.inr (.inl (b,d))))
def outBit (i : Fin 32) : Pc k := .inr (.inr (.inr (.inr (.inl i))))
def halt (b : Bool) : Pc k := .inr (.inr (.inr (.inr (.inr (.inl b)))))
def port (i : Fin (k+1)) : Pc k := .inr (.inr (.inr (.inr (.inr (.inr i)))))

def emit : Fin 33 → Pc k
  | ⟨0,_⟩ => halt true
  | ⟨i+1,hi⟩ => outBit ⟨i,by omega⟩

def finish (g b : Bool) : Pc k := if g && b then emit 32 else halt b

def edge (g gate : Bool) (r : Head) : Option Bool → Pc k
  | some d => if gate then stash d (ingest r d) else readAt false (ingest r d)
  | none => if gate then back (flag true r) else finish g (flag false r)

theorem allocate (k : ℕ) :
    ∃ h : ℕ, ∃ e : Pc k ≃ Fin (h+1), e (readAt true (done none))=0 := by
  classical
  let : Fintype Short := Fintype.ofInjective shapeShort short_inj
  let h := Fintype.card (Pc k) - 1
  have hp : 0 < Fintype.card (Pc k) := Fintype.card_pos_iff.mpr ⟨halt false⟩
  let e : Pc k ≃ Fin (h+1) := Fintype.equivFinOfCardEq (by unfold h; omega)
  exact ⟨h,e.trans (Equiv.swap (e (readAt true (done none))) 0),by simp⟩

variable (g : Bool) (go : Bool → Fin (k+1)) (e : Pc k ≃ Fin (h+1))
  (K : Fin (k+1) → Instr h)

/-- Port instructions are already placed in the common address space.
In particular K may return to readAt false, not via a free jump. -/
def native : Pc k → Instr h
  | .inl (gate,r) => (6,false,fun d => e (edge g gate r d))
  | .inr (.inl (d,r)) => (3,d,fun _ => e (readAt true r))
  | .inr (.inr (.inl b)) => (4,false,fun d => e (match d with
      | none => port (go b)
      | some a => pushB b a))
  | .inr (.inr (.inr (.inl (b,d)))) => (5,d,fun _ => e (back b))
  | .inr (.inr (.inr (.inr (.inl i)))) =>
    (7,targetBit i.val,fun _ => e (emit ⟨i.val,Nat.lt_trans i.isLt (by decide)⟩))
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (0,b,fun _ => e (halt b))
  | .inr (.inr (.inr (.inr (.inr (.inr i))))) => K i

def program : Code h := fun i => native g go e K (e.symm i)

theorem fetch (i : Pc k) : program g go e K (e i) = native g go e K i := by
  simp [program]

variable (y : Bits)

def view (i : Pc k) (u : ℕ) (a b o : Bits) :=
  evolve (program g go e K) g u (e i) [] y a b o

def costBit (gate : Bool) : ℕ := if gate then 2 else 1

theorem read_bit (gate : Bool) (r : Head) (d : Bool) (u : ℕ) (a b : Bits) :
    view g go e K y (readAt gate r) u a (d::b) [] =
    view g go e K y (readAt gate (ingest r d)) (u-costBit gate)
      (if gate then d::a else a) b [] := by
  cases u with
  | zero => cases gate <;> rfl
  | succ u =>
    cases gate with
    | false =>
      unfold view
      rewrite [step,fetch]
      rfl
    | true =>
      unfold view
      rewrite [step,fetch]
      change evolve _ g u (e (stash d (ingest r d))) [] y a b [] = _
      cases u with
      | zero => rfl
      | succ u =>
        rewrite [step,fetch]
        rfl

theorem read_fragment (gate : Bool) (s : Option Book) (bs : Bits) (pre : Short)
    (len : bs.length+pre.val.length=14) (u : ℕ) (a b : Bits) :
    view g go e K y (readAt gate (s,pre)) u a (bs++b) [] =
    view g go e K y
      (readAt gate (done (some (feed (s.getD blank) (bs.reverse++pre.val)))))
      (u-costBit gate*bs.length) (if gate then bs.reverse++a else a) b [] := by
  induction bs generalizing pre u a with
  | nil =>
    have := pre.property
    simp only [List.length_nil] at len
    omega
  | cons d ds ih =>
    rw [List.cons_append,read_bit]
    rw [List.length_cons] at len
    cases ds with
    | nil =>
      have full : ¬ (d::pre.val).length < 14 := by
        rw [List.length_cons]
        simp only [List.length_nil] at len
        omega
      have stepDone : ingest (s,pre) d =
          done (some (feed (s.getD blank) (d::pre.val))) := by
        rw [ingest,dite_eq_right full]
      rewrite [stepDone,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
      rfl
    | cons z zs =>
      have ok : (d::pre.val).length < 14 := by
        rw [List.length_cons]
        rw [List.length_cons] at len
        omega
      have hlen : (z::zs).length + (d::pre.val).length = 14 := by
        rw [List.length_cons (a:=d)]
        omega
      rw [show ingest (s,pre) d=(s,⟨d::pre.val,ok⟩) by rw [ingest,dite_eq_left ok]]
      rewrite [ih _ hlen,Nat.sub_sub,List.length_cons (a:=d),Nat.mul_succ,
        Nat.add_comm (costBit gate)]
      have rev (w : Bits) : (d::z::zs).reverse++w = (z::zs).reverse++(d::w) := by
        rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      rewrite [rev pre.val,rev a]
      cases gate <;> rfl

theorem read_row (gate : Bool) (s : Option Book) {r : Bits} (w : r.length=14)
    (u : ℕ) (a b : Bits) :
    view g go e K y (readAt gate (done s)) u a (r.reverse++b) [] =
    view g go e K y (readAt gate (done (some (feed (s.getD blank) r))))
      (u-costBit gate*14) (if gate then r++a else a) b [] := by
  have one := read_fragment g go e K y gate s r.reverse ⟨[],by decide⟩
    (by rw [List.length_reverse,w]; rfl) u a b
  change _ = view _ _ _ _ _ (readAt gate (done (some
    (feed (s.getD blank) (r.reverse.reverse++[]))))) _ _ _ _ at one
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,w] at one
  exact one

theorem sweep (gate : Bool) (rs : List Bits) (ok : width rs) (u : ℕ) (a b : Bits) :
    view g go e K y (readAt gate (done none)) u a (tape rs ++ b) [] =
    view g go e K y (readAt gate (done (seen rs)))
      (u-costBit gate*14*rs.length) (if gate then rs.flatten++a else a) b [] := by
  induction rs generalizing b with
  | nil => simp [tape,seen]
  | cons r rs ih =>
    have rest : width rs := fun w h => ok w (by simp [h])
    have w := ok r (by simp)
    have tapeStep : tape (r::rs)=tape rs ++ r.reverse := by
      rw [tape,tape,List.flatten_cons,List.reverse_append]
    rewrite [tapeStep,List.append_assoc,ih rest,read_row g go e K y gate _ w,
      get_seen,Nat.sub_sub,List.length_cons,Nat.mul_succ,List.flatten_cons,List.append_assoc]
    cases gate <;> rfl

theorem restore (b : Bool) (xs zs : Bits) (u : ℕ) :
    view g go e K y (back b) u xs zs [] =
    view g go e K y (port (go b)) (u-(2*xs.length+1)) [] (xs.reverse++zs) [] := by
  induction xs generalizing zs u with
  | nil =>
    cases u with
    | zero => rfl
    | succ u =>
      unfold view
      rewrite [step,fetch]
      rfl
  | cons d ds ih =>
    have drop : view g go e K y (back b) u (d::ds) zs [] =
        view g go e K y (back b) (u-2) ds (d::zs) [] := by
      cases u with
      | zero => rfl
      | succ u =>
        unfold view
        rewrite [step,fetch]
        change evolve _ g u (e (pushB b d)) [] y ds zs [] = _
        cases u with
        | zero => rfl
        | succ u =>
          rewrite [step,fetch]
          rfl
    rw [drop,ih,Nat.sub_sub,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,show 2+(2*ds.length+1)=2*(ds.length+1)+1 by omega]

theorem gate_run {rs : List Bits} (ok : width rs) (u : ℕ) :
    view g go e K y (readAt true (done none)) u [] (tape rs) [] =
    view g go e K y (port (go (result true rs))) (u-(56*rs.length+2))
      [] (tape rs) [] := by
  have front := sweep g go e K y true rs ok u [] []
  rw [List.append_nil,ite_eq_left rfl,List.append_nil] at front
  have eof (v : ℕ) :
      view g go e K y (readAt true (done (seen rs))) v rs.flatten [] [] =
      view g go e K y (back (result true rs)) (v-1) rs.flatten [] [] := by
    cases v with
    | zero => rfl
    | succ v =>
      unfold view
      rewrite [step,fetch]
      rfl
  rewrite [front,eof,restore,tape_length ok,List.append_nil,Nat.sub_sub,Nat.sub_sub,
    show costBit true*14*rs.length+(1+(2*(14*rs.length)+1))=56*rs.length+2 by
      change 2*14*rs.length+(1+(2*(14*rs.length)+1))=_
      omega]
  rfl

theorem send (i : ℕ) (hi : i<33) (u : ℕ) (o : Bits) :
    view g go e K y (emit ⟨i,hi⟩) u [] [] o =
    view g go e K y (halt true) (u-i) [] [] ((token i).reverse++o) := by
  induction i generalizing u o with
  | zero => rfl
  | succ i ih =>
    have one : view g go e K y (emit ⟨i+1,hi⟩) u [] [] o =
        view g go e K y (emit ⟨i,by omega⟩) (u-1) [] [] (targetBit i::o) := by
      cases u with
      | zero => rfl
      | succ u =>
        unfold view
        rewrite [step,fetch]
        rfl
    rw [one,ih,Nat.sub_sub,Nat.add_comm 1 i,token,List.reverse_cons,
      List.append_assoc,List.singleton_append]

theorem stopped (b : Bool) (u : ℕ) (o : Bits) :
    view g go e K y (halt b) u [] [] o =
      if 1 ≤ u then if g && !y.isEmpty then none else some (b,o.reverse) else none := by
  cases u with
  | zero => rfl
  | succ u =>
    unfold view
    rewrite [step,fetch,ite_eq_left (show 1≤u+1 by omega)]
    rfl

def priceOut (g b : Bool) : ℕ := if g && b then 32 else 0
def answer (g b : Bool) : Bits := if g && b then token 32 else []

theorem finish_run (b : Bool) (u : ℕ) :
    view g go e K y (finish g b) u [] [] [] =
      if priceOut g b+1 ≤ u then
        if g && !y.isEmpty then none else some (b,answer g b)
      else none := by
  unfold finish priceOut answer
  by_cases hc : (g && b)=true
  · have h := (Bool.and_eq_true_iff.mp hc).2
    subst b
    rewrite [ite_eq_left hc,ite_eq_left hc,ite_eq_left hc,send,stopped,List.append_nil,
      List.reverse_reverse]
    change (if 1≤u-32 then if g && !y.isEmpty then none else some (true,token 32)
      else none) = _
    simp only [show 1≤u-32 ↔ 32+1≤u by omega]
  · rewrite [ite_eq_right hc,ite_eq_right hc,ite_eq_right hc,stopped]
    rfl

def lastFee (g : Bool) (rs : List Bits) := 14*rs.length+2+priceOut g (result false rs)

theorem terminal_run {rs : List Bits} (ok : width rs) (u : ℕ) :
    view g go e K y (readAt false (done none)) u [] (tape rs) [] =
      if lastFee g rs ≤ u then
        if g && !y.isEmpty then none else some (result false rs,answer g (result false rs))
      else none := by
  have front := sweep g go e K y false rs ok u [] []
  rw [List.append_nil,ite_eq_right (by decide : ¬ false=true)] at front
  have eof (v : ℕ) :
      view g go e K y (readAt false (done (seen rs))) v [] [] [] =
      view g go e K y (finish g (result false rs)) (v-1) [] [] [] := by
    cases v with
    | zero => rfl
    | succ v =>
      unfold view
      rewrite [step,fetch]
      rfl
  have paid : (priceOut g (result false rs)+1 ≤ u-costBit false*14*rs.length-1) =
      (lastFee g rs ≤ u) := by
    unfold lastFee
    change (priceOut g (result false rs)+1 ≤ u-1*14*rs.length-1) = _
    apply propext
    omega
  rewrite [front,eof,finish_run]
  simp only [paid]

theorem first_halt {rs : List Bits} (ok : width rs) :
    view g go e K [] (readAt false (done none)) (lastFee g rs) [] (tape rs) [] =
      some (result false rs,answer g (result false rs)) ∧
    view g go e K [] (readAt false (done none)) (lastFee g rs-1) [] (tape rs) [] = none := by
  have pos : 0 < lastFee g rs := by unfold lastFee; omega
  rw [terminal_run g go e K [] ok,terminal_run g go e K [] ok,
    ite_eq_left (Nat.le_refl _),ite_eq_right (show ¬ lastFee g rs ≤ lastFee g rs-1 by omega)]
  simp

/-! These contracts name T, Y and Z. They cannot be discharged by
the untrusted input or by a statement of the final answer. -/

theorem exact_gate {rs : List Bits} {n p m : ℕ} {T : ZMod p} {Y : ZMod n}
    (ne : rs≠[]) (hp : Resident rs true m T) (hn : Resident rs false m Y) :
    result true rs=true ↔ T=0 ∧ Y≠0 := by
  rw [on_rows ne,test]
  change (zero (scan rs) true && !(zero (scan rs) false))=true ↔ _
  have neg : ∀ b : Bool, (!b)=true ↔ ¬ b=true := by decide
  rw [Bool.and_eq_true,neg,zero_test hp,zero_test hn]

theorem exact_terminal {rs : List Bits} {n m : ℕ} {Z : ZMod n}
    (ne : rs≠[]) (hn : Resident rs false m Z) :
    result false rs=true ↔ Z=0 := by
  rw [on_rows ne]
  exact zero_test hn

theorem joint {r s : List Bits} {n p m : ℕ} {T : ZMod p} {Y Z : ZMod n}
    (nr : r≠[]) (ns : s≠[]) (hp : Resident r true m T)
    (hy : Resident r false m Y) (hz : Resident s false m Z) :
    (result true r && result false s)=true ↔ T=0 ∧ Y≠0 ∧ Z=0 := by
  rw [Bool.and_eq_true,exact_gate nr hp hy,exact_terminal ns hz,and_assoc]

end BitRace.Replay.ProbeCold.Judge
