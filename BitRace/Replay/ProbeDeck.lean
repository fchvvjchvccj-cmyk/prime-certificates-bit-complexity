import BitRace.Replay.ProbeCodec
import BitRace.Replay.ProbeRotor

/-!
The head of the paid duplex scan. The all-one first band needs only
the common phase. The third band postpones a possible top pulse until
the turn, where it changes the outgoing carry by precisely sixteen.
Consequently three lanes per price suffice in both seed modes together.
These are logical states for finite control, not an enumerated table.

This file connects the native high pass to the arithmetic end maps.
The actual lower pass, its four numeric output values, and all costs
after the nine-rail frame are separate obligations.
-/
namespace BitRace.Replay.ProbeCold.Deck

open Arithmetic (val)
open Bands (Memory Trial Lane Cursor price signed radix follow)
open Duplex (Stamp Machine summary tags marked middle)
open Rotor (pulse)
open BitRace.Replay.ProbeCarry (Carry)

abbrev Key := Trial × Fin 3
abbrev Bank := Codec.Bank Key
abbrev Driver := Bool × Trial × Cursor

/-- A word of signed carry storage, total also away from reachable states. -/
def wrap (w : ℤ) : Memory :=
  ⟨(w+31).toNat%63,Nat.mod_lt _ (by decide)⟩

theorem wrap_eq (c : Memory) : wrap (signed c) = c := by
  apply Fin.ext
  change ((c.val : ℤ)-31+31).toNat%63 = c.val
  rw [Int.sub_add_cancel,Int.toNat_natCast,Nat.mod_eq_of_lt c.isLt]

def dark (_ : Stamp) : Bool := false
def lit (_ : Stamp) : Bool := true

theorem off (zs : List Stamp) : Bands.weight (zs.map dark)=0 := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    change 2*Bands.weight (zs.map dark)+0=0
    omega

theorem all_set (zs : List Stamp) : Bands.weight (zs.map lit) = radix zs-1 := by
  have h := Arithmetic.ones zs.length
  change ((val (zs.map (fun _ => true)) : ℕ) : ℤ) = ((2^zs.length : ℕ) : ℤ)-1
  rw [List.map_const']
  omega

theorem stable_div (w : ℤ) (hw : -15 ≤ w ∧ w ≤ 62) (j : ℕ) :
    w/(2^min 6 j) = w/(2^j) := by
  by_cases small : j ≤ 6
  · rw [min_eq_right small]
  have large : 6 ≤ j := by omega
  have step : ∀ p : ℤ, 64 ≤ p → w/p = if w<0 then -1 else 0 := by
    intro p hp
    split
    · exact Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [min_eq_left large]
  exact (step _ (by decide)).trans
    (step _ (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0<2) large))).symm

/-- Replacing the all-one lane by the capped phase is valid even
on arbitrary incoming carries, not just the initial zero. -/
def first (h : ℕ) (q : Trial) (c : Memory) : Memory :=
  wrap ((signed c+price q)/2^h-price q)

theorem first_exact (zs : List Stamp) (q : Trial) (c : Memory) :
    first (min 6 zs.length) q c = follow dark lit q zs c := by
  have hc := Bands.slot c
  unfold Carry at hc
  have hq := Bands.price_range q
  have eq : signed c+(32*Bands.weight (zs.map dark)-price q*Bands.weight (zs.map lit)) =
      (signed c+price q)-price q*radix zs := by
    rw [off,all_set]
    ring
  have h := Bands.quotient_lane dark lit q zs c
  rw [eq,Int.sub_mul_ediv_right _ _ (ne_of_gt (Bands.radix_pos zs))] at h
  rw [first,stable_div (signed c+price q) (by omega) zs.length,← show signed (follow dark lit q zs c) =
    (signed c+price q)/2^zs.length-price q from h,wrap_eq]

def lo (z : Stamp) := !z.1.1
def mid (z : Stamp) := z.1.2.2.1
def hi (z : Stamp) := z.1.2.2.2

def modulus (i : Lane) : Stamp → Bool :=
  match i.val with
  | 0 => lit
  | 1 => lo
  | 2 => mid
  | _ => hi

def seed (seen : Bool) (i : Lane) : Stamp → Bool :=
  match i.val with
  | 2 => if seen then dark else pulse false
  | 3 => pulse true
  | _ => dark

/-- Only needed when there is no nonempty fourth band. -/
def Dry (seen : Bool) (zs : List Stamp) : Prop :=
  seen=false → 32*Bands.weight (zs.map (pulse false)) = 16*radix zs

def adjust (seen : Bool) (c : Memory) : Memory :=
  if seen then c else wrap (signed c+16)

theorem third_exact {seen : Bool} {zs : List Stamp} (dry : Dry seen zs)
    (q : Trial) (c : Memory) :
    adjust seen (follow dark mid q zs c) = follow (seed seen 2) mid q zs c := by
  cases seen with
  | true => rfl
  | false =>
    change wrap (signed (follow dark mid q zs c)+16) =
      follow (pulse false) mid q zs c
    have h := Bands.quotient_lane (pulse false) mid q zs c
    rw [dry rfl,show signed c + (16*radix zs - price q*Bands.weight (zs.map mid)) =
      signed c+(32*Bands.weight (zs.map dark)-price q*Bands.weight (zs.map mid))+16*radix zs by
        rw [off]; ring,
      BitRace.Replay.ProbeCarry.seed_carry (Bands.radix_pos zs),
      ← Bands.quotient_lane dark mid q zs c] at h
    rw [← h,wrap_eq]

def xbit (r : Key) : Stamp → Bool :=
  match r.2.val with
  | 2 => pulse true
  | _ => dark

def nbit (r : Key) : Stamp → Bool :=
  match r.2.val with
  | 0 => lo
  | 1 => mid
  | _ => hi

def bank (zs : List Stamp) : Bank := Codec.build Prod.fst xbit nbit zs

def expose (seen : Bool) (s : Bank) : Bands.Desk :=
  fun q i c => match i.val with
    | 0 => first s.phase.val q c
    | 1 => Codec.act (s.cells (q,0)) c
    | 2 => adjust seen (Codec.act (s.cells (q,1)) c)
    | _ => Codec.act (s.cells (q,2)) c

theorem exact_maps {seen : Bool} {zs : List Stamp} (dry : Dry seen zs) :
    expose seen (bank zs) = Bands.table (seed seen) modulus zs := by
  funext q i c
  have cases4 := (by decide : ∀ k : Fin 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3) i
  rcases cases4 with rfl|rfl|rfl|rfl
  · change first (Codec.build Prod.fst xbit nbit zs).phase.val q c =
      follow dark lit q zs c
    rw [Codec.level,first_exact]
  · exact Codec.realize Prod.fst xbit nbit zs (q,0) c
  · exact (congrArg (adjust seen) (Codec.realize Prod.fst xbit nbit zs (q,1) c)).trans
      (third_exact dry q c)
  · exact Codec.realize Prod.fst xbit nbit zs (q,2) c

theorem bank_bound : @Fintype.card Bank (Codec.finiteBank Key) ≤ 2^579 := by
  let : Fintype Bank := Codec.finiteBank Key
  have h := Codec.record_bits (I:=Key)
  have size : Fintype.card Key = 48 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rw [size,show 3+12*48=579 by decide] at h
  exact h

def ready (seen : Bool) (f : Bands.Desk) : Driver :=
  let q := Bands.choose f
  (seen,q,Bands.ingress (f q))

def put (s : Bank) (z : Stamp) : Bank :=
  Codec.push s Prod.fst (fun i => xbit i z) (fun i => nbit i z)

def update (t : Driver) (z : Stamp) : Driver :=
  (t.1,t.2.1,fun i => Bands.stepCarry t.2.1 (t.2.2 i) (seed t.1 i z) (modulus i z))

def send (t : Driver) (z : Stamp) (i : Lane) : Bool :=
  Bands.bitOut t.2.1 (t.2.2 i) (seed t.1 i z) (modulus i z)

def machine : Machine Bank Driver where
  seed := Codec.blank
  absorb := put
  turn seen s := ready (seen.getD false) (expose (seen.getD false) s)
  advance := update
  extra t z := (send t z 0,send t z 1,send t z 2,send t z 3,false)

/-- The original paid rotor and its two low control fields remain in place. -/
def both := Rotor.equip machine

theorem stored (c : Bool) (rs : List Tri) :
    (summary machine c rs).2 = bank (tags machine c rs) := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    let q := summary machine (debt c r) rs
    let z := Duplex.stamp q (PaidRows.cell c r)
    change put (summary machine (debt c r) rs).2 z =
      put (bank (tags machine (debt c r) rs)) z
    rw [ih]

theorem top_signal {j : ℕ} (hj : 0 < j) :
    32*((val (Rotor.impulse j j) : ℕ) : ℤ) = 16*(2:ℤ)^j := by
  cases j with
  | zero => omega
  | succ k =>
    rw [Rotor.impulse_value (Nat.lt_succ_self k)]
    change 32*(2:ℤ)^k = 16*(2:ℤ)^(k+1)
    rw [pow_succ]
    omega

def found (p : List Pair) : Bool :=
  (summary machine (fields p).2.debt (fields p).1).1.getD false

theorem markings {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    found p = (!x.isEmpty) ∧ Dry (!x.isEmpty) (marked machine p) ∧
    (marked machine p).map (pulse true) = Rotor.impulse p.length x.length := by
  obtain ⟨_,hit,_,_,active,dry⟩ := Rotor.profile machine sh.high (Rotor.tail_end sh)
  have e := congrArg Prod.fst (Rotor.oldHigh machine (fields p).2.debt (fields p).1)
  change (summary (Rotor.equip machine) (fields p).2.debt (fields p).1).1 =
    (summary machine (fields p).2.debt (fields p).1).1 at e
  rw [e] at hit
  have len : (fields p).1.length = p.length := rows_length _ _
  rw [Rotor.oldTags,len] at active dry
  refine ⟨hit,?_,active⟩
  intro bad
  have empty : x=[] := by
    cases x with
    | nil => rfl
    | cons => cases bad
  have h : (marked machine p).map (pulse false) = Rotor.impulse p.length p.length :=
    dry empty
  rw [h,Bands.weight,radix,Duplex.marked_length]
  exact top_signal (j:=p.length) (by have := sh.big; omega)

def reference (p : List Pair) (x : Bits) :=
  Bands.table (seed (!x.isEmpty)) modulus (marked machine p)

def startLow (p : List Pair) (x : Bits) :=
  ready (!x.isEmpty) (reference p x)

theorem exact_turn {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    middle machine p = startLow p x := by
  obtain ⟨hit,dry,_⟩ := markings sh
  change ready (found p) (expose (found p)
    (summary machine (fields p).2.debt (fields p).1).2) = _
  rw [stored,hit]
  change ready (!x.isEmpty) (expose (!x.isEmpty) (bank (marked machine p))) = _
  exact congrArg (ready (!x.isEmpty)) (exact_maps dry)

def hand (p : List Pair) (x : Bits) : Driver × Rotor.State :=
  (startLow p x,!x.isEmpty,Rotor.belt p.length (Rotor.lag p.length x) 0)

theorem exact_hand {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    middle both p = hand p x := by
  have h := (Rotor.start_shape machine sh).2.1
  rw [exact_turn sh] at h
  exact h

/-- Native aliasing, no uncharged jump. The high read on empty B
is precisely the one command added to nine commands per row. -/
theorem paid {k : ℕ} (K : Code k) (go : Driver × Rotor.State → Fin (k+1)) :
    ∃ h : ℕ, ∃ e : Duplex.Addr (Bank × Rotor.Meter) (Driver × Rotor.State) k ≃ Fin (h+1),
    e (Duplex.left (Duplex.start both) PaidRows.beginRow) = 0 ∧
    ∀ (n : ℕ) (p : List Pair) (x : Bits), Shape n p x →
    ∀ (g : Bool) (y : Bits) (u : ℕ),
      evolve (Duplex.table both go e K) g u 0 [] y [] (frame p) [] =
      Duplex.view both go e K g y (Duplex.right (hand p x) Duplex.beginLow)
        (u-(9*p.length+1)) (Duplex.aTape both p) [] := by
  classical
  let : Fintype Bank := Codec.finiteBank Key
  obtain ⟨h,e,entry⟩ := Duplex.allocate both k
  refine ⟨h,e,entry,?_⟩
  intro n p x sh g y u
  rw [Duplex.forward_pass both go e K g y entry,exact_hand sh]

end BitRace.Replay.ProbeCold.Deck
