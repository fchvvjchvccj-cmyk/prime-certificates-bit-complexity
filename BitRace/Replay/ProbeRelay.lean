import BitRace.Replay.ProbeFive
import BitRace.Replay.ProbeResidue
import BitRace.EF.TraceFive

/-!
Two addresses for a single finite consumer.  One receives the paid
nine-rail seed; the other retains the untouched four-rail frame.  The
latter is not a composite verdict.  The machine equation below makes
no assumption about either continuation.

The fixed trace at 3 uses the same recurrence at the two actual moduli.
A zero on both sides forces the first address, even for non-prime n.
No cheap converse is asserted for composite n, and the nonzero test
on the shorter main trace remains independent.
-/

namespace BitRace.Replay.ProbeCold.Relay

open BitRace.EF
open BitRace.EF.TraceFive (Spec)
open Arithmetic (Domain dataQ decoded decoded_frame)
open Five (key prefixFee token untouched)
open Duplex (bTape exitReg projectB)
open Deck (both)

variable {n j Q : ℕ} {p : List Pair} {x : Bits}

/-! The positive and negative directions on actual trace indices. -/

theorem conserved {R : Type} [CommRing R] {U : ℕ → R} (s : Spec U) (i : ℕ) :
    U (i+1)^2 + U i^2 + 5 = 3 * U (i+1) * U i := by
  induction i with
  | zero =>
    change U 1^2 + U 0^2 + 5 = 3 * U 1 * U 0
    rw [s.start,s.first]
    ring
  | succ i ih =>
    change U (i+2)^2 + U (i+1)^2 + 5 = 3 * U (i+2) * U (i+1)
    rw [s.step i]
    linear_combination ih

theorem paired {R : Type} [CommRing R] {U : ℕ → R} (s : Spec U) (i : ℕ) :
    U (2*i) = U i^2-2 ∧ U (2*i+1) = U (i+1)*U i-3 := by
  induction i with
  | zero =>
    change U 0=U 0^2-2 ∧ U 1=U 1*U 0-3
    rw [s.start,s.first]
    constructor <;> ring
  | succ i ih =>
    have even : U (2*i+2) = U (i+1)^2-2 := by
      rw [s.step (2*i),ih.2,ih.1]
      have inv := conserved s i
      linear_combination -inv
    rw [show 2*(i+1) = 2*i+2 by omega]
    refine ⟨even,?_⟩
    change U (2*i+2+1) = U (i+2)*U (i+1)-3
    rw [show 2*i+2+1=2*i+1+2 by omega,s.step (2*i+1),
      show 2*i+1+1=2*i+2 by omega,even,ih.2,s.step i]
    ring

theorem aux_exact (wide : 3≤j) {T : ℕ → ZMod (2^j-1)} (t : Spec T) :
    T (2^j/4) = 0 ↔ Nat.Prime (2^j-1) ∧ j%4=3 := by
  apply MersenneThree.trace_iff wide T t.first
  intro i
  rw [Nat.mul_comm i 2]
  exact (paired t i).1

theorem input_sign (dom : Domain n j Q) : n%4=3 := by
  have four : 4 ∣ n+1 := by
    rw [dom.eq]
    have h := dom.wide
    have d : 4 ∣ 2^j := Nat.pow_dvd_pow 2 (show 2≤j by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _
  have := Nat.mod_eq_zero_of_dvd four
  omega

theorem required (dom : Domain n j Q)
    {T : ℕ → ZMod (2^j-1)} {U : ℕ → ZMod n} (t : Spec T) (s : Spec U)
    (aux : T (2^j/4)=0) (top : U ((n+1)/4)=0) :
    key n j=true ∧ Nat.Prime (2^j-1) ∧ (Q%5=3 ∨ Q%5=4) := by
  obtain ⟨hp,hj⟩ := (aux_exact dom.wide t).mp aux
  have r := TraceFive.primary (input_sign dom) s top
  have passTag : key n j=true := by rw [key,decide_eq_true_eq]; exact ⟨hj,r⟩
  exact ⟨passTag,hp,(TraceFive.quotientResidue hj dom.eq).mp r⟩

theorem no_pair (dom : Domain n j Q) (off : key n j=false)
    {T : ℕ → ZMod (2^j-1)} {U : ℕ → ZMod n} (t : Spec T) (s : Spec U) :
    ¬(T (2^j/4)=0 ∧ U ((n+1)/4)=0) := by
  rintro ⟨aux,top⟩
  have h := (required dom t s aux top).1
  rw [off] at h
  contradiction

theorem prime_pair (dom : Domain n j Q) (hp : n.Prime)
    {T : ℕ → ZMod (2^j-1)} {U : ℕ → ZMod n} (t : Spec T) (s : Spec U) :
    (T (2^j/4)=0 ∧ U ((n+1)/4)=0) ↔ Nat.Prime (2^j-1) ∧ key n j=true := by
  rw [aux_exact dom.wide t,TraceFive.primaryPrime hp (input_sign dom) s,
    key,decide_eq_true_eq,and_assoc]

/-! Stack layout, exact charged work, and the real payload. -/

abbrev Register := Deck.Driver × Rotor.State
abbrev Board (k : ℕ) := Duplex.Addr (Deck.Bank × Rotor.Meter) Register k

def bill (g : Bool) (n j : ℕ) (tag : Bool) :=
  prefixFee g n j + if tag then 23*j+2 else 0

def tapeOf (tag : Bool) (p : List Pair) := if tag then bTape both p else frame p
def basic (tag : Bool) (b : Bits) := if tag then projectB b else b

theorem difference (g : Bool) (n j : ℕ) :
    bill g n j true = bill g n j false + (23*j+2) ∧
    bill g n j true = n.size + 45*j + 8 + (if g then 0 else 33) ∧
    bill g n j false = n.size + 22*j + 6 + (if g then 0 else 33) := by
  refine ⟨rfl,?_,rfl⟩
  change n.size+22*j+6+(if g then 0 else 33)+(23*j+2) =
    n.size+45*j+8+(if g then 0 else 33)
  omega

/-- This is room for the prefix and one halt only, not a bound for K. -/
theorem room (g tag : Bool) (dom : Domain n j Q) (big : 65≤n.size) :
    bill g n j tag + 1 < n.size*(n.size/2+1) := by
  obtain ⟨lo,hi⟩ := Duplex.prefix_room dom big
  obtain ⟨_,on,off⟩ := difference g n j
  apply Nat.lt_of_le_of_lt _ hi
  cases tag with
  | false => rw [off]; split <;> omega
  | true => rw [on]; split <;> omega

theorem preserved (hs : Shape n p x) (tag : Bool) :
    basic tag (tapeOf tag p) = frame p ∧
    dataQ (basic tag (tapeOf tag p)) = decoded p ∧
    (tapeOf tag p).length = (if tag then 9 else 4)*p.length := by
  cases tag with
  | false => exact ⟨rfl,decoded_frame hs,frame_length p⟩
  | true =>
    have h := Duplex.rawB both p
    exact ⟨h,(congrArg dataQ h).trans (decoded_frame hs),Duplex.b_length both p⟩

theorem prepared_seeds (hs : Shape n p x) :
    Residue.readWn (tapeOf true p) = 2^(n.size+4)%n ∧
    Arithmetic.val (Rotor.readWp (tapeOf true p)) = 2^(n.size+4)%(2^p.length-1) ∧
    Bands.price (exitReg both p).1.2.1 = (2:ℤ)^(n.size+4)/(n:ℤ) ∧
    Bands.signed ((exitReg both p).1.2.2 3)=0 ∧
    (exitReg both p).2.2=(Duplex.middle both p).2.2 := by
  obtain ⟨cost,stop⟩ := Residue.final_trial hs
  exact ⟨Residue.live hs,Rotor.wp_value Deck.machine hs,cost,stop,
    (Rotor.wp_bits Deck.machine hs).1⟩

variable {k a h : ℕ}
variable (F : Fin (k+1)) (go : Register → Fin (k+1))

def nextPc (tag : Bool) (p : List Pair) : Fin (k+1) :=
  if tag then go (exitReg both p) else F

variable (e : Board k ≃ Fin (a+1)) (f : Five.Place a ≃ Fin (h+1)) (K : Code k)

def route (tag : Bool) : Fin (a+1) := if tag then 0 else e (.inr F)

def machine (g : Bool) : Code h :=
  Five.code (!g) (route F e) f (Duplex.table both go e K)

def cost (g : Bool) (n j : ℕ) := bill g n j (key n j)

theorem run_to (first : e (Duplex.left (Duplex.start both) PaidRows.beginRow)=0)
    (startPc : f Five.initial=0) (hs : Shape n p x) (g : Bool) (z : Bits) (u : ℕ) :
    run h (machine F go e f K g) g n (if g then z else token 32) u =
    evolve K g (u-cost g n p.length) (nextPc F go (key n p.length) p)
      [] (untouched g z) [] (tapeOf (key n p.length) p) [] := by
  rw [machine,Five.valid_word _ _ _ startPc hs,cost]
  cases key n p.length with
  | false =>
    exact Duplex.inside both go e K g _ F [] (untouched g z) [] (frame p) []
  | true =>
    change evolve (Duplex.table both go e K) g (u-prefixFee g n p.length)
      0 [] (untouched g z) [] (frame p) [] = _
    rewrite [Duplex.enter both go e K g (untouched g z) first,Nat.sub_sub]
    rfl

theorem adjacent (first : e (Duplex.left (Duplex.start both) PaidRows.beginRow)=0)
    (startPc : f Five.initial=0) (hs : Shape n p x)
    (g : Bool) (z : Bits) (d : ℕ) (out : Bool × Bits) :
    (run h (machine F go e f K g) g n (if g then z else token 32)
        (cost g n p.length+d)=some out ∧
     run h (machine F go e f K g) g n (if g then z else token 32)
        (cost g n p.length+d-1)=none) ↔
    (evolve K g d (nextPc F go (key n p.length) p) [] (untouched g z) []
        (tapeOf (key n p.length) p) []=some out ∧
     evolve K g (d-1) (nextPc F go (key n p.length) p) [] (untouched g z) []
        (tapeOf (key n p.length) p) []=none) := by
  rw [run_to F go e f K first startPc hs,run_to F go e f K first startPc hs,
    show cost g n p.length+d-cost g n p.length=d by omega,
    show cost g n p.length+d-1-cost g n p.length=d-1 by omega]

/-- The true trace equations force the nine-rail continuation, whether
or not the modulus is prime. This is not their verification by K. -/
theorem on_pair (first : e (Duplex.left (Duplex.start both) PaidRows.beginRow)=0)
    (startPc : f Five.initial=0) (hs : Shape n p x) (g : Bool) (z : Bits) (u : ℕ)
    {T : ℕ → ZMod (2^p.length-1)} {U : ℕ → ZMod n} (t : Spec T) (s : Spec U)
    (aux : T (2^p.length/4)=0) (top : U ((n+1)/4)=0) :
    run h (machine F go e f K g) g n (if g then z else token 32) u =
    evolve K g (u-(n.size+45*p.length+8+(if g then 0 else 33)))
      (go (exitReg both p)) [] (untouched g z) [] (bTape both p) [] := by
  have tag := (required (Arithmetic.forward hs) t s aux top).1
  rewrite [run_to F go e f K first startPc hs,cost,tag,(difference g n p.length).2.1]
  rfl

theorem bypass (first : e (Duplex.left (Duplex.start both) PaidRows.beginRow)=0)
    (startPc : f Five.initial=0) (hs : Shape n p x) (off : key n p.length=false)
    (g : Bool) (z : Bits) (u : ℕ) :
    run h (machine F go e f K g) g n (if g then z else token 32) u =
    evolve K g (u-(n.size+22*p.length+6+(if g then 0 else 33)))
      F [] (untouched g z) [] (frame p) [] := by
  rewrite [run_to F go e f K first startPc hs,cost,off,(difference g n p.length).2.2]
  rfl

/-- No universal speedup follows when comparing tails on different
layouts. A strict saving holds exactly under this inequality. -/
theorem break_even (g : Bool) (n j d₄ d₉ : ℕ) :
    bill g n j false + d₄ < bill g n j true + d₉ ↔ d₄ < 23*j+2+d₉ := by
  rw [(difference g n j).1]
  omega

theorem deploy (F : Fin (k+1)) (go : Register → Fin (k+1)) (K : Code k) :
    ∃ h : ℕ, ∃ P : Bool → Code h, ∀ n : ℕ,
      (∀ j Q, Domain n j Q → ∃ p x, Shape n p x ∧ p.length=j ∧
        dataQ (basic (key n j) (tapeOf (key n j) p))=Q ∧
        (tapeOf (key n j) p).length=(if key n j then 9 else 4)*j ∧
        (key n j=true →
          Residue.readWn (tapeOf (key n j) p)=2^(n.size+4)%n ∧
          Arithmetic.val (Rotor.readWp (tapeOf (key n j) p))=2^(n.size+4)%(2^j-1)) ∧
        (∀ (g : Bool) (z : Bits) (u : ℕ),
          run h (P g) g n (if g then z else token 32) u =
          evolve K g (u-cost g n j) (nextPc F go (key n j) p)
            [] (untouched g z) [] (tapeOf (key n j) p) []) ∧
        (∀ y, y≠token 32 → ∀ u, run h (P false) false n y u =
          if fee n j + min 32 y.length + 2 ≤ u then some (false,[]) else none)) ∧
      ((¬∃ j Q, Domain n j Q) → ∃ d, 1 ≤ d ∧ d ≤ 9*n.size+7 ∧
        ∀ (g : Bool) (y : Bits) (u : ℕ),
          run h (P g) g n y u =
            if d ≤ u then (if g && !y.isEmpty then none else some (false,[])) else none) := by
  classical
  let : Fintype Deck.Bank := Codec.finiteBank Deck.Key
  obtain ⟨a,e,first⟩ := Duplex.allocate both k
  obtain ⟨h,f,startPc⟩ := Five.reserve a
  refine ⟨h,machine F go e f K,fun n => ⟨?_,?_⟩⟩
  · intro j Q dom
    obtain ⟨p,x,hs,rfl,rfl⟩ := Arithmetic.reverse dom
    obtain ⟨_,qData,len⟩ := preserved hs (key n p.length)
    refine ⟨p,x,hs,rfl,qData,len,?_,run_to F go e f K first startPc hs,?_⟩
    · intro on
      rw [on]
      exact ⟨(prepared_seeds hs).1,(prepared_seeds hs).2.1⟩
    · exact Five.bad_token (route F e) f (Duplex.table both go e K) startPc hs
  · intro miss
    obtain ⟨d,lo,hi,eq⟩ :=
      Five.outside (route F e) f (Duplex.table both go e K) startPc miss
    exact ⟨d,lo,hi,fun g => eq (!g) g⟩

end BitRace.Replay.ProbeCold.Relay
