import BitRace.Replay.ProbeBands

/-!
Finite compression of high-first carry functions. For the first five
rows the numerator is kept exactly. At the sixth row it is converted
to a threshold; every later row changes only this threshold and base.
All current rows in a bank share one counter, so there is no repeated
tag bit or individual length field. The equality below ranges over all
63 carries and all words, not a test of selected examples.

The representation bound is a bound on logical records. It does not
claim that enumerating the finite program would be practical.
-/
namespace BitRace.Replay.ProbeCold.Codec

open Bands (Memory Trial signed store restore slot price digit_ok stepCarry
  follow)
open BitRace.Replay.ProbeCarry (Carry Digit Valid value pack pack_bounds
  pack_injective emit base cut lower grow grow_spec six_valid six_spec join)

/-- Numerator after k high-first steps, with a low digit prepended. -/
def Range (k : ℕ) (a : ℤ) : Prop :=
  -31*(2^k-1) ≤ a ∧ a ≤ 32*(2^k-1)

theorem range_next {k : ℕ} {a d : ℤ} (ok : Range k a) (hd : Digit d) :
    Range (k+1) (d+2*a) := by
  unfold Range at ok ⊢
  unfold Digit at hd
  rw [pow_succ]
  omega

theorem range_short {k : ℕ} {a : ℤ} (ok : Range k a) (lt : k < 6) :
    -961 ≤ a ∧ a ≤ 992 := by
  have le : (2:ℤ)^k ≤ 32 :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 5))
  unfold Range at ok
  omega

theorem range_out {k : ℕ} {a c : ℤ} (ok : Range k a) (hc : Carry c) :
    Carry ((c+a)/2^k) := by
  have pos : 0 < (2:ℤ)^k := by positivity
  unfold Range at ok
  unfold Carry at hc ⊢
  constructor
  · exact Int.le_ediv_of_mul_le pos (by omega)
  · have step : (c+a)/2^k < 32 := Int.ediv_lt_of_lt_mul pos (by omega)
    omega

theorem short_step (k : ℕ) (a c d : ℤ) :
    (c+(d+2*a))/2^(k+1) = ((c+d)/2+a)/2^k := by
  rw [join (by decide : (0:ℤ)<2),pow_succ,Int.mul_comm ((2:ℤ)^k) 2,
    Int.mul_comm a 2,Int.add_assoc]

structure Early where
  height : ℕ
  arg : ℤ
  small : height < 6
  cert : Range height arg

structure Late where
  offset : ℤ
  edge : ℤ
  cert : Valid offset edge

abbrev Token := Early ⊕ Late

def empty : Token := .inl ⟨0,0,by decide,by unfold Range; decide⟩

def liftSix (a : ℤ) (cert : Range 6 a) : Late :=
  ⟨base a,BitRace.Replay.ProbeCarry.cap (cut a),six_valid (show -1953 ≤ a ∧ a ≤ 2016 from cert)⟩

def addLow (s : Token) (d : ℤ) (hd : Digit d) : Token :=
  match s with
  | .inl a =>
    if h : a.height+1 < 6 then
      .inl ⟨a.height+1,d+2*a.arg,h,range_next a.cert hd⟩
    else
      .inr (liftSix (d+2*a.arg) (by
        have eq : a.height+1=6 := by have := a.small; omega
        rw [← eq]
        exact range_next a.cert hd))
  | .inr a =>
    .inr ⟨lower a.offset (2*a.edge-d),BitRace.Replay.ProbeCarry.cap (2*a.edge-d),grow a.cert hd⟩

def act (s : Token) (c : Memory) : Memory :=
  match s with
  | .inl a => store ((signed c+a.arg)/2^a.height) (range_out a.cert (slot c))
  | .inr a => store (value a.offset a.edge (signed c)) (emit a.cert (slot c))

theorem act_early (a : Early) (c : Memory) :
    signed (act (.inl a) c) = (signed c+a.arg)/2^a.height :=
  restore _ (range_out a.cert (slot c))

theorem act_late (a : Late) (c : Memory) :
    signed (act (.inr a) c) = value a.offset a.edge (signed c) :=
  restore _ (emit a.cert (slot c))

theorem signed_inj {a b : Memory} (eq : signed a = signed b) : a=b := by
  apply Fin.ext
  unfold signed at eq
  omega

theorem initial (c : Memory) : act empty c = c := by
  apply signed_inj
  rw [empty,act_early]
  change (signed c+0)/1 = signed c
  rw [Int.add_zero,Int.ediv_one]

theorem move (s : Token) (q : Trial) (x n : Bool) (c : Memory) :
    act (addLow s (Bands.digit q x n) (digit_ok q x n)) c = act s (stepCarry q c x n) := by
  apply signed_inj
  cases s with
  | inl a =>
    rw [act_early a,stepCarry,restore]
    simp only [addLow]
    split
    · rw [act_early]
      exact short_step a.height a.arg (signed c) (Bands.digit q x n)
    · rename_i h
      have eq : a.height+1=6 := by have := a.small; omega
      rw [act_late]
      have h6 := short_step a.height a.arg (signed c) (Bands.digit q x n)
      rw [eq] at h6
      exact (six_spec (Bands.digit q x n+2*a.arg) (slot c)).trans h6
  | inr a =>
    simp only [addLow,act_late,stepCarry,restore]
    exact grow_spec a.offset a.edge (Bands.digit q x n) (slot c)


def stage : Token → Fin 7
  | .inl a => ⟨a.height,by have := a.small; omega⟩
  | .inr _ => 6

def payload : Token → Fin 3969
  | .inl a => ⟨(a.arg + 961).toNat,by have := range_short a.cert a.small; omega⟩
  | .inr a => ⟨(pack a.offset a.edge).toNat,by have := pack_bounds a.cert; omega⟩

theorem token_ext {s t : Token} (h : stage s = stage t)
    (k : payload s = payload t) : s=t := by
  have sh := congrArg Fin.val h
  have sk := congrArg Fin.val k
  cases s with
  | inl a =>
    have ra := range_short a.cert a.small
    cases t with
    | inl b =>
      have rb := range_short b.cert b.small
      change a.height = b.height at sh
      change (a.arg + 961).toNat = (b.arg + 961).toNat at sk
      have arg : a.arg=b.arg := by omega
      obtain ⟨u,v,su,sv⟩ := a
      obtain ⟨m,n,sm,sn⟩ := b
      change u=m at sh
      change v=n at arg
      subst m n
      rfl
    | inr b =>
      change a.height = 6 at sh
      have := a.small
      omega
  | inr a =>
    cases t with
    | inl b =>
      change 6 = b.height at sh
      have := b.small
      omega
    | inr b =>
      have ra := pack_bounds a.cert
      have rb := pack_bounds b.cert
      change (pack a.offset a.edge).toNat = (pack b.offset b.edge).toNat at sk
      obtain ⟨off,edge⟩ := pack_injective a.cert b.cert (by omega)
      obtain ⟨u,v,su⟩ := a
      obtain ⟨m,n,sm⟩ := b
      change u=m at off
      change v=n at edge
      subst m n
      rfl

theorem growth (s : Token) (d : ℤ) (hd : Digit d) :
    (stage (addLow s d hd)).val = min 6 ((stage s).val+1) := by
  cases s with
  | inl a =>
    simp only [addLow]
    split
    · change a.height+1 = min 6 (a.height+1)
      omega
    · change 6 = min 6 (a.height+1)
      omega
  | inr _ => rfl

/-- Even with many trial prices and lanes there is just one counter. -/
structure Bank (I : Type) where
  phase : Fin 7
  cells : I → Token
  aligned : ∀ i, stage (cells i) = phase

variable {I α : Type}

def encoding (b : Bank I) : Fin 7 × (I → Fin 3969) :=
  (b.phase,fun i => payload (b.cells i))

theorem encoding_injective : Function.Injective (encoding (I:=I)) := by
  intro a b eq
  have level : a.phase=b.phase := congrArg Prod.fst eq
  have same : a.cells=b.cells := by
    funext i
    apply token_ext ((a.aligned i).trans (level.trans (b.aligned i).symm))
    exact congrFun (congrArg Prod.snd eq) i
  obtain ⟨pa,ca,ha⟩ := a
  obtain ⟨pb,cb,hb⟩ := b
  change pa=pb at level
  change ca=cb at same
  subst pb cb
  rfl

noncomputable abbrev finiteBank (I : Type) [Fintype I] : Fintype (Bank I) := by
  classical
  exact Fintype.ofInjective encoding encoding_injective

theorem bank_size [Fintype I] [Fintype (Bank I)] :
    Fintype.card (Bank I) ≤ 7*3969^Fintype.card I := by
  classical
  have h := Fintype.card_le_of_injective (encoding (I:=I)) encoding_injective
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  exact h

theorem record_bits [Fintype I] [Fintype (Bank I)] :
    Fintype.card (Bank I) ≤ 2^(3+12*Fintype.card I) := by
  apply (bank_size (I:=I)).trans
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

def blank : Bank I := ⟨0,fun _ => empty,fun _ => rfl⟩

def push (b : Bank I) (q : I → Trial) (x n : I → Bool) : Bank I where
  phase := ⟨min 6 (b.phase.val+1),by omega⟩
  cells i := addLow (b.cells i) (Bands.digit (q i) (x i) (n i)) (digit_ok _ _ _)
  aligned i := by
    apply Fin.ext
    rw [growth,b.aligned]

/-- The word is little endian; recursion reads the far end first. -/
def build (q : I → Trial) (x n : I → α → Bool) : List α → Bank I
  | [] => blank
  | z::zs => push (build q x n zs) q (fun i => x i z) (fun i => n i z)

theorem level (q : I → Trial) (x n : I → α → Bool) (zs : List α) :
    (build q x n zs).phase.val = min 6 zs.length := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    change min 6 ((build q x n zs).phase.val+1) = min 6 (zs.length+1)
    rw [ih]
    omega

theorem realize (q : I → Trial) (x n : I → α → Bool) (zs : List α)
    (i : I) (c : Memory) :
    act ((build q x n zs).cells i) c = follow (x i) (n i) (q i) zs c := by
  induction zs generalizing c with
  | nil => exact initial c
  | cons z zs ih =>
    exact (move ((build q x n zs).cells i) (q i) (x i z) (n i z) c).trans
      (ih (stepCarry (q i) c (x i z) (n i z)))

/-- Recover the four end maps for every price from one bank, not
from a stored collection of arbitrary 63-entry functions. -/
abbrev Index := Trial × Bands.Lane

def book (x n : Bands.Rails α) (zs : List α) : Bank Index :=
  build Prod.fst (fun r => x r.2) (fun r => n r.2) zs

def read (b : Bank Index) : Bands.Desk :=
  fun q i => act (b.cells (q,i))

theorem exact_table (x n : Bands.Rails α) (zs : List α) :
    read (book x n zs) = Bands.table x n zs := by
  funext q i c
  exact realize (I:=Index) Prod.fst (fun r => x r.2) (fun r => n r.2) zs (q,i) c

theorem compressed (x n : Bands.Rails α) (zs : List α)
    (low : Bands.raw x zs < Bands.raw n zs) (high : Bands.raw n zs < 2*Bands.raw x zs) :
    let f := read (book x n zs)
    let q := Bands.choose f
    price q = (32*Bands.raw x zs)/(Bands.raw n zs) ∧
    signed (Bands.outgoing (f q))=0 ∧
    Bands.combine (Bands.radix zs)
      (fun i => Bands.weight (Bands.output (x i) (n i) q zs (Bands.ingress (f q) i))) =
      (32*Bands.raw x zs)%(Bands.raw n zs) := by
  rw [exact_table]
  exact Bands.certified x n zs low high

end BitRace.Replay.ProbeCold.Codec
