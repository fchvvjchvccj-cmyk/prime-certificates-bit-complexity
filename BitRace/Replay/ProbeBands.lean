import BitRace.Replay.ProbeArithmetic
import BitRace.Replay.ProbeCarry

/-!
Arithmetic contract for four advancing bit lanes.  Each column carries
two arrays of input bits.  A high-first pass composes end-carry maps;
their adjacent values determine the four starting carries of a low-first
pass.  The selector uses only those maps.  No division of a long word
is an instruction: division and powers occur only in specifications.

A map has domain and codomain Fin 63.  This module does not assert that
a shorter encoding has been used, nor does it charge for a surrounding
machine.  The positive input condition belongs to the caller.
-/
namespace BitRace.Replay.ProbeCold.Bands

open Arithmetic
open BitRace.Replay.ProbeCarry (Carry Digit)

abbrev Memory := Fin 63
abbrev Trial := Fin 16
abbrev Lane := Fin 4
abbrev Cursor := Lane → Memory
abbrev EndMap := Lane → Memory → Memory
abbrev Desk := Trial → EndMap

def signed (c : Memory) : ℤ := (c.val : ℤ) - 31
def price (q : Trial) : ℤ := 16 + q.val

theorem slot (c : Memory) : Carry (signed c) := by
  unfold Carry signed
  have h := c.isLt
  omega

theorem price_range (q : Trial) : 16 ≤ price q ∧ price q ≤ 31 := by
  unfold price
  have h := q.isLt
  omega

theorem cover {r : ℤ} (h : 16 ≤ r ∧ r ≤ 31) : ∃ q : Trial, price q = r := by
  refine ⟨⟨(r-16).toNat,by omega⟩,?_⟩
  change 16 + ((r-16).toNat : ℤ) = r
  omega

def store (c : ℤ) (h : Carry c) : Memory :=
  ⟨(c+31).toNat,by unfold Carry at h; omega⟩

theorem restore (c : ℤ) (h : Carry c) : signed (store c h) = c := by
  unfold Carry at h
  change ((c+31).toNat : ℤ)-31=c
  omega

def clean : Memory := store 0 (by unfold Carry; decide)

theorem clean_zero : signed clean=0 := restore _ _

def digit (q : Trial) (x n : Bool) : ℤ :=
  32*(x.toNat : ℤ)-price q*n.toNat

theorem digit_ok (q : Trial) (x n : Bool) : Digit (digit q x n) := by
  have h (b : Bool) : 0 ≤ (b.toNat : ℤ) ∧ (b.toNat : ℤ) ≤ 1 := by
    cases b <;> decide
  exact BitRace.Replay.ProbeCarry.bounded_digit (h x) (h n) (price_range q)

def stepCarry (q : Trial) (c : Memory) (x n : Bool) : Memory :=
  store ((signed c + digit q x n)/2)
    (BitRace.Replay.ProbeCarry.carry_step (slot c) (digit_ok q x n))

def bitOut (q : Trial) (c : Memory) (x n : Bool) : Bool :=
  decide ((signed c + digit q x n)%2=1)

theorem conserve_bit (q : Trial) (c : Memory) (x n : Bool) :
    signed c + digit q x n =
      ((bitOut q c x n).toNat : ℤ) + 2*signed (stepCarry q c x n) := by
  rw [stepCarry,restore,bitOut]
  generalize signed c + digit q x n = t
  by_cases one : t%2=1
  · rw [decide_eq_true one,Bool.toNat_true]
    omega
  · rw [decide_eq_false one,Bool.toNat_false]
    omega

variable {α : Type}

abbrev Rails (α : Type) := Lane → α → Bool

def weight (w : Bits) : ℤ := val w
def radix (zs : List α) : ℤ := 2^zs.length

theorem weight_cons (b : Bool) (bs : Bits) :
    weight (b::bs) = 2*weight bs + b.toNat := rfl

theorem weight_range (bs : Bits) :
    0 ≤ weight bs ∧ weight bs < (2 : ℤ)^bs.length := by
  have low := small bs
  unfold weight
  exact ⟨by omega,Int.ofNat_lt.mpr low⟩

theorem radix_pos (zs : List α) : 0 < radix zs := by
  unfold radix
  positivity

def follow (x n : α → Bool) (q : Trial) : List α → Memory → Memory
  | [], c => c
  | z::zs, c => follow x n q zs (stepCarry q c (x z) (n z))

def output (x n : α → Bool) (q : Trial) : List α → Memory → Bits
  | [], _ => []
  | z::zs, c =>
    bitOut q c (x z) (n z) :: output x n q zs (stepCarry q c (x z) (n z))

theorem output_length (x n : α → Bool) (q : Trial) (zs : List α) (c : Memory) :
    (output x n q zs c).length = zs.length := by
  induction zs generalizing c with
  | nil => rfl
  | cons z zs ih => rw [output,List.length_cons,ih,List.length_cons]

theorem one_place {a b x n v w y r q p t : ℤ}
    (top : a+(32*v-q*w)=r+2*b)
    (tail : b+(32*x-q*n)=y+p*t) :
    a+(32*(2*x+v)-q*(2*n+w)) = 2*y+r+p*2*t := by
  calc
    _ = a+(32*v-q*w)+2*(32*x-q*n) := by ring
    _ = r+2*(b+(32*x-q*n)) := by rw [top]; ring
    _ = _ := by rw [tail]; ring

theorem conserve_lane (x n : α → Bool) (q : Trial) (zs : List α) (c : Memory) :
    signed c + (32*weight (zs.map x)-price q*weight (zs.map n)) =
      weight (output x n q zs c) + radix zs*signed (follow x n q zs c) := by
  induction zs generalizing c with
  | nil =>
    change signed c+(32*0-price q*0)=0+1*signed c
    ring
  | cons z zs ih =>
    rw [List.map_cons,List.map_cons,output,follow,weight_cons,weight_cons,weight_cons,
      show radix (z::zs)=radix zs*2 by unfold radix; rw [List.length_cons,pow_succ]]
    exact one_place (conserve_bit q c (x z) (n z)) (ih _)

theorem quotient_lane (x n : α → Bool) (q : Trial) (zs : List α) (c : Memory) :
    signed (follow x n q zs c) =
      (signed c + (32*weight (zs.map x)-price q*weight (zs.map n)))/radix zs := by
  have ok := weight_range (output x n q zs c)
  rw [output_length] at ok
  change 0 ≤ weight (output x n q zs c) ∧ weight (output x n q zs c) < radix zs at ok
  rw [conserve_lane,Int.add_mul_ediv_left _ _ (ne_of_gt (radix_pos zs)),
    Int.ediv_eq_zero_of_lt ok.1 ok.2,Int.zero_add]

def combine (p : ℤ) (x : Lane → ℤ) : ℤ :=
  x 0 + p*(x 1 + p*(x 2 + p*x 3))

theorem extend_range {p a b w : ℤ} (hp : 0 < p)
    (ha : 0 ≤ a ∧ a < p) (hb : 0 ≤ b ∧ b < w) :
    0 ≤ a+p*b ∧ a+p*b < p*w := by
  have lo := Int.mul_nonneg (by omega : 0 ≤ p) hb.1
  have hi := Int.mul_le_mul_of_nonneg_left (show b+1≤w by omega) (by omega : 0≤p)
  rw [Int.mul_add,Int.mul_one] at hi
  omega

theorem combine_range (p : ℤ) (x : Lane → ℤ) (hp : 0 < p)
    (h : ∀ i, 0 ≤ x i ∧ x i < p) :
    0 ≤ combine p x ∧ combine p x < p^4 := by
  have g := extend_range hp (h 0) (extend_range hp (h 1) (extend_range hp (h 2) (h 3)))
  rw [show p*(p*(p*p))=p^4 by ring] at g
  exact g

theorem four_places (p q tail : ℤ) (x n y c : Lane → ℤ)
    (zero : c 0=0)
    (l0 : c 0+(32*x 0-q*n 0)=y 0+p*c 1)
    (l1 : c 1+(32*x 1-q*n 1)=y 1+p*c 2)
    (l2 : c 2+(32*x 2-q*n 2)=y 2+p*c 3)
    (l3 : c 3+(32*x 3-q*n 3)=y 3+p*tail) :
    32*combine p x-q*combine p n = combine p y+p^4*tail := by
  have f0 : 32*x 0-q*n 0=y 0+p*c 1-c 0 := by omega
  have f1 : 32*x 1-q*n 1=y 1+p*c 2-c 1 := by omega
  have f2 : 32*x 2-q*n 2=y 2+p*c 3-c 2 := by omega
  have f3 : 32*x 3-q*n 3=y 3+p*tail-c 3 := by omega
  unfold combine
  calc
    _ = (32*x 0-q*n 0) + p*((32*x 1-q*n 1)+p*((32*x 2-q*n 2)+p*(32*x 3-q*n 3))) := by
      ring
    _ = _ := by rw [f0,f1,f2,f3,zero]; ring

def ingress (f : EndMap) : Cursor :=
  let c1 := f 0 clean
  let c2 := f 1 c1
  let c3 := f 2 c2
  fun i => match i.val with
    | 0 => clean
    | 1 => c1
    | 2 => c2
    | _ => c3

def outgoing (f : EndMap) : Memory := f 3 (ingress f 3)

def raw (x : Rails α) (zs : List α) : ℤ :=
  combine (radix zs) (fun i => weight (zs.map (x i)))

theorem raw_range (x : Rails α) (zs : List α) :
    0 ≤ raw x zs ∧ raw x zs < radix zs^4 := by
  apply combine_range _ _ (radix_pos zs)
  intro i
  have h := weight_range (zs.map (x i))
  rw [List.length_map] at h
  exact h

variable (x n : Rails α)

def table (zs : List α) : Desk :=
  fun q i => follow (x i) (n i) q zs

def written (zs : List α) (q : Trial) : ℤ :=
  combine (radix zs)
    (fun i => weight (output (x i) (n i) q zs (ingress (table x n zs q) i)))

theorem written_range (zs : List α) (q : Trial) :
    0 ≤ written x n zs q ∧ written x n zs q < radix zs^4 := by
  apply combine_range _ _ (radix_pos zs)
  intro i
  have h := weight_range (output (x i) (n i) q zs (ingress (table x n zs q) i))
  rw [output_length] at h
  exact h

theorem conserved (zs : List α) (q : Trial) :
    32*raw x zs - price q*raw n zs =
      written x n zs q + radix zs^4*signed (outgoing (table x n zs q)) := by
  let c := ingress (table x n zs q)
  apply four_places (radix zs) (price q) (signed (outgoing (table x n zs q)))
    (fun i => weight (zs.map (x i))) (fun i => weight (zs.map (n i)))
    (fun i => weight (output (x i) (n i) q zs (c i)))
    (fun i => signed (c i))
  · exact clean_zero
  · exact conserve_lane (x 0) (n 0) q zs (c 0)
  · exact conserve_lane (x 1) (n 1) q zs (c 1)
  · exact conserve_lane (x 2) (n 2) q zs (c 2)
  · exact conserve_lane (x 3) (n 3) q zs (c 3)

theorem terminal (zs : List α) (q : Trial) :
    signed (outgoing (table x n zs q)) =
      (32*raw x zs - price q*raw n zs) / (radix zs^4) := by
  have h := written_range x n zs q
  rw [conserved,Int.add_mul_ediv_left _ _ (show radix zs^4 ≠ 0 by omega),
    Int.ediv_eq_zero_of_lt h.1 h.2,Int.zero_add]

/-- The arithmetic selector sees only a finite tuple of carry maps.
It is total even when no quotient passes, a case excluded below. -/
def accepted (f : Desk) : Finset Trial :=
  Finset.univ.filter (fun q => 0 ≤ signed (outgoing (f q)))

def choose (f : Desk) : Trial :=
  if hit : (accepted f).Nonempty then (accepted f).max' hit else 0

theorem qualifies (f : Desk) (q : Trial) :
    q ∈ accepted f ↔ 0 ≤ signed (outgoing (f q)) := by
  simp [accepted]

theorem maximum (f : Desk) (hit : (accepted f).Nonempty) :
    choose f ∈ accepted f ∧ ∀ k ∈ accepted f, k ≤ choose f := by
  rw [choose,dite_eq_left hit]
  exact ⟨Finset.max'_mem _ hit,fun k h => Finset.le_max' _ k h⟩

theorem eligible (zs : List α) (q : Trial) :
    q ∈ accepted (table x n zs) ↔
      0 ≤ (32*raw x zs - price q*raw n zs)/(radix zs^4) := by
  rw [qualifies,terminal]

theorem selected (zs : List α) (low : raw x zs < raw n zs)
    (high : raw n zs < 2*raw x zs) :
    BitRace.Replay.ProbeCarry.Wins (raw n zs) (raw x zs) (radix zs^4)
      (price (choose (table x n zs))) := by
  obtain ⟨v,hv,_⟩ := BitRace.Replay.ProbeCarry.unique_winner low high (raw_range n zs).2
  obtain ⟨probe,hp⟩ := cover hv.1
  have member : probe ∈ accepted (table x n zs) := by
    rw [eligible,hp]
    exact hv.2.1
  obtain ⟨passes,dominates⟩ := maximum (table x n zs) ⟨probe,member⟩
  refine ⟨price_range _,(eligible x n zs _).mp passes,?_⟩
  intro k lower upper good
  obtain ⟨i,eq⟩ := cover ⟨lower,upper⟩
  have ok : i ∈ accepted (table x n zs) := by
    rw [eligible,eq]
    exact good
  have ord : i.val ≤ (choose (table x n zs)).val := dominates i ok
  rw [← eq]
  unfold price
  omega

/-- Four seam inputs, one physical bit per lane at each row. The
canonical output and zero carry follow from the selected trial. -/
theorem certified (zs : List α) (low : raw x zs < raw n zs)
    (high : raw n zs < 2*raw x zs) :
    let f := table x n zs
    let q := choose f
    price q = (32*raw x zs)/(raw n zs) ∧
    signed (outgoing (f q))=0 ∧
    written x n zs q = (32*raw x zs)%(raw n zs) := by
  have top := (raw_range n zs).2
  have good := selected x n zs low high
  obtain ⟨v,_,uniq,rem,_,_,zero⟩ := BitRace.Replay.ProbeCarry.unique_winner low high top
  have eq := uniq _ good
  rw [← eq] at rem zero
  refine ⟨(BitRace.Replay.ProbeCarry.wins_iff (w:=radix zs^4) low high (by omega) _).mp good,?_,?_⟩
  · exact (terminal x n zs _).trans zero
  · have null := (terminal x n zs _).trans zero
    have e := conserved x n zs (choose (table x n zs))
    rw [null,Int.mul_zero,Int.add_zero] at e
    exact e.symm.trans rem

end BitRace.Replay.ProbeCold.Bands
