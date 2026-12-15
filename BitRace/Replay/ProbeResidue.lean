import BitRace.Replay.ProbeDeck

/-!
The four live outputs on the paid return pass. Their little-endian
weights are taken from the emitted rail bits, not recomputed by a
postulated arithmetic continuation. No assertion is made about the
work needed after this prepared state.
-/
namespace BitRace.Replay.ProbeCold.Residue

open Arithmetic (val rails)
open Bands (Lane price signed radix)
open Duplex (Stamp marked middle exitReg parseB bTape)
open Deck (machine both seed modulus)
open Rotor (pulse)

def source (p : List Pair) := marked machine p

def pulseWord (x : Bits) := seed (!x.isEmpty)

theorem count (p : List Pair) : (source p).length = p.length :=
  Duplex.marked_length _ _

theorem tags (zs : List Stamp) :
    rails (zs.flatMap (fun z => Duplex.four z.1)) =
      (val (zs.map (fun z => z.1.1)),val (zs.map (fun z => z.1.2.1)),
       val (zs.map Deck.mid),val (zs.map Deck.hi)) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have step : rails ((z::zs).flatMap (fun b => Duplex.four b.1)) =
        let r := rails (zs.flatMap (fun b => Duplex.four b.1))
        (2*r.1+z.1.1.toNat,2*r.2.1+z.1.2.1.toNat,
          2*r.2.2.1+z.1.2.2.1.toNat,2*r.2.2.2+z.1.2.2.2.toNat) := rfl
    rewrite [step,ih]
    rfl

theorem values {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    val ((source p).map Deck.lo) = Arithmetic.lowBlock p ∧
    val ((source p).map Deck.mid) = Arithmetic.mi p ∧
    val ((source p).map Deck.hi) = val x := by
  have t := tags (source p)
  have h : (source p).flatMap (fun z => Duplex.four z.1) = (frame p).reverse := by
    rw [source,marked,Duplex.tags_four,frame,List.reverse_reverse]
  rw [h,Arithmetic.delivered sh] at t
  have lo : val ((source p).map (fun z => z.1.1))=Arithmetic.lo p := congrArg Prod.fst t.symm
  have u : val ((source p).map Deck.mid)=Arithmetic.mi p :=
    congrArg (fun r => r.2.2.1) t.symm
  have v : val ((source p).map Deck.hi)=val x :=
    congrArg (fun r => r.2.2.2) t.symm
  refine ⟨?_,u,v⟩
  have comp := Arithmetic.complement ((source p).map (fun z => z.1.1))
  have same : inverted ((source p).map (fun z => z.1.1))=(source p).map Deck.lo := by
    rewrite [inverted,List.map_map]
    rfl
  have a := Arithmetic.complement (p.map Prod.fst)
  rw [same,lo,List.length_map,count] at comp
  rw [List.length_map] at a
  unfold Arithmetic.lowBlock
  unfold Arithmetic.lo at comp
  omega

theorem actual_n {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    Bands.raw modulus (source p) = (n:ℤ) := by
  obtain ⟨l,u,v⟩ := values sh
  have eq := Arithmetic.word_eval p x
  rw [← sh.encoded,Arithmetic.canon] at eq
  have cast := congrArg (fun a : ℕ => (a:ℤ)) eq
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.natCast_pow] at cast
  change Bands.weight ((source p).map Deck.lit) + radix (source p) *
    (Bands.weight ((source p).map Deck.lo) + radix (source p) *
    (Bands.weight ((source p).map Deck.mid) + radix (source p) *
     Bands.weight ((source p).map Deck.hi))) = (n:ℤ)
  rw [Deck.all_set]
  unfold radix Bands.weight
  rw [count,l,u,v]
  calc
    _ = (2:ℤ)^p.length * ((1:ℤ)+Arithmetic.lowBlock p + (2:ℤ)^p.length*
        (Arithmetic.mi p + (2:ℤ)^p.length*val x)) - 1 := by ring
    _ = n := (congrArg (fun u : ℤ => u - 1) cast.symm).trans (Int.add_sub_cancel (n:ℤ) 1)

theorem twice_seed {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    2 * Bands.raw (pulseWord x) (source p) = (2:ℤ)^n.size := by
  have len : n.size=3*p.length+x.length := by
    rw [← Nat.size_eq_bits_len,sh.encoded,word_length]
  have room := Rotor.fit_room sh.high
  have sz : (fields p).1.length=p.length := rows_length _ _
  rw [sz] at room
  obtain ⟨_,dry,sig⟩ := Deck.markings sh
  change (source p).map (pulse true)=Rotor.impulse p.length x.length at sig
  rw [len]
  cases x with
  | nil =>
    have endbit : 32*Bands.weight ((source p).map (pulse false))=16*radix (source p) :=
      dry rfl
    have end' : 2*Bands.weight ((source p).map (pulse false))=radix (source p) := by omega
    change 2*(Bands.weight ((source p).map Deck.dark)+radix (source p)*
      (Bands.weight ((source p).map Deck.dark)+radix (source p)*
      (Bands.weight ((source p).map (pulse false))+radix (source p)*
       Bands.weight ((source p).map (pulse true))))) = (2:ℤ)^(3*p.length+0)
    have top : Bands.weight ((source p).map (pulse true))=0 := by
      rewrite [sig,Bands.weight,List.length_nil,Rotor.no_impulse]
      rfl
    rw [Deck.off,top,Nat.add_zero,Nat.mul_comm 3 p.length,pow_mul]
    have r : (2:ℤ)^p.length=radix (source p) := by rw [radix,count]
    rw [r]
    calc
      _ = (radix (source p))^2 * (2*Bands.weight ((source p).map (pulse false))) := by ring
      _ = _ := by rw [end']; ring
  | cons y ys =>
    rw [List.length_cons] at room sig
    have top : Bands.weight ((source p).map (pulse true))=(2:ℤ)^ys.length := by
      rewrite [sig,Bands.weight,Rotor.impulse_value (by omega : ys.length < p.length)]
      rfl
    change 2*(Bands.weight ((source p).map Deck.dark)+radix (source p)*
      (Bands.weight ((source p).map Deck.dark)+radix (source p)*
      (Bands.weight ((source p).map Deck.dark)+radix (source p)*
       Bands.weight ((source p).map (pulse true))))) = (2:ℤ)^(3*p.length+(ys.length+1))
    rw [Deck.off,top,pow_add,Nat.mul_comm 3 p.length,pow_mul,pow_succ (2:ℤ) ys.length]
    unfold radix
    rw [count]
    ring

theorem bounds {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    Bands.raw (pulseWord x) (source p) < Bands.raw modulus (source p) ∧
    Bands.raw modulus (source p) < 2*Bands.raw (pulseWord x) (source p) := by
  have len : n.size=3*p.length+x.length := by
    rw [← Nat.size_eq_bits_len,sh.encoded,word_length]
  have hj := sh.big
  have odd : (n+1)%2 = 0 := by
    obtain ⟨t,ht⟩ := (Arithmetic.exact_two_part (Arithmetic.forward sh)).1
    rw [ht,Nat.mul_mod,(Arithmetic.radix_size sh.big).2,Nat.zero_mul]
  have m : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
  have zero := (Arithmetic.radix_size (show 3 ≤ n.size-1 by omega)).2
  have high := Nat.lt_size_self n
  have power : 2^n.size=2^(n.size-1)*2 := by
    rw [← pow_succ,show n.size-1+1=n.size by omega]
  have a := twice_seed sh
  change 2*Bands.raw (pulseWord x) (source p) = ((2^n.size : ℕ):ℤ) at a
  rw [actual_n sh]
  omega

theorem certified {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    let t := Deck.startLow p x
    price t.2.1 = (2:ℤ)^(n.size+4)/(n:ℤ) ∧
    signed (Bands.outgoing (Deck.reference p x t.2.1))=0 ∧
    Bands.written (pulseWord x) modulus (source p) t.2.1 =
      (2:ℤ)^(n.size+4)%(n:ℤ) := by
  obtain ⟨l,h⟩ := bounds sh
  have id : 32*Bands.raw (pulseWord x) (source p) = (2:ℤ)^(n.size+4) := by
    rw [pow_add,← twice_seed sh]
    ring
  have c := Bands.certified (pulseWord x) modulus (source p) l h
  rw [id,actual_n sh] at c
  exact c

/-- Only the physical four middle output tracks are read; each is
little endian in the original order after resolving the stack reversal. -/
def blocks (b : Bits) := ((parseB b).map Rotor.firstFour).reverse

def pick (i : Lane) (r : PaidRows.Cell × PaidRows.Cell) : Bool :=
  match i.val with
  | 0 => r.2.1
  | 1 => r.2.2.1
  | 2 => r.2.2.2.1
  | _ => r.2.2.2.2

def field (b : Bits) (i : Lane) := (blocks b).map (pick i)

def rawOutput (b : Bits) :=
  Bands.combine (radix (blocks b)) (fun i => Bands.weight (field b i))

def readWn (b : Bits) := (rawOutput b).toNat

theorem bit_lane (t : Deck.Driver) (z : Stamp) (i : Lane) :
    pick i (Rotor.firstFour (Duplex.wide machine t z)) = Deck.send t z i := by
  have cases4 := (by decide : ∀ k : Fin 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3) i
  rcases cases4 with rfl|rfl|rfl|rfl <;> rfl

theorem emitted (zs : List Stamp) (t : Deck.Driver) (i : Lane) :
    ((Duplex.extras machine t zs).map Rotor.firstFour).map (pick i) =
      Bands.output (seed t.1 i) (modulus i) t.2.1 zs (t.2.2 i) := by
  induction zs generalizing t with
  | nil => rfl
  | cons z zs ih =>
    rewrite [Duplex.extras,List.map_cons,List.map_cons,bit_lane,ih]
    rfl

theorem unroll (p : List Pair) :
    blocks (bTape both p) =
      (Duplex.extras machine (middle machine p) (source p)).map Rotor.firstFour := by
  rewrite [blocks,both,(Rotor.preserve machine p).2,bTape,Duplex.readB_exact,
    List.map_reverse,List.reverse_reverse]
  rfl

theorem field_exact {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) (i : Lane) :
    let t := Deck.startLow p x
    field (bTape both p) i =
      Bands.output (pulseWord x i) (modulus i) t.2.1 (source p) (t.2.2 i) := by
  rw [field,unroll,Deck.exact_turn sh]
  exact emitted (source p) (Deck.startLow p x) i

theorem length (p : List Pair) : (blocks (bTape both p)).length = p.length := by
  have h := congrArg List.length (emitted (source p) (middle machine p) 0)
  rw [List.length_map,Bands.output_length,count] at h
  rw [unroll]
  exact h

theorem connected {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    rawOutput (bTape both p) =
      Bands.written (pulseWord x) modulus (source p) (Deck.startLow p x).2.1 := by
  unfold rawOutput Bands.written
  rw [show radix (blocks (bTape both p)) = radix (source p) by unfold radix; rw [length,count]]
  apply congrArg (Bands.combine (radix (source p)))
  funext i
  exact congrArg Bands.weight (field_exact sh i)

theorem live {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    readWn (bTape both p) = 2^(n.size+4)%n := by
  rw [readWn,connected sh,(certified sh).2.2]
  change ((↑(2^(n.size+4) : ℕ) : ℤ)%(↑n : ℤ)).toNat = _
  rw [← Int.natCast_emod,Int.toNat_natCast]

theorem exits (zs : List Stamp) (t : Deck.Driver) :
    (Duplex.finish machine t zs).1 = t.1 ∧
    (Duplex.finish machine t zs).2.1 = t.2.1 ∧
    ∀ i, (Duplex.finish machine t zs).2.2 i =
      Bands.follow (seed t.1 i) (modulus i) t.2.1 zs (t.2.2 i) := by
  induction zs generalizing t with
  | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
  | cons z zs ih => exact ih (Deck.update t z)

theorem final_trial {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    let t := (exitReg both p).1
    price t.2.1 = (2:ℤ)^(n.size+4)/(n:ℤ) ∧ signed (t.2.2 3)=0 := by
  obtain ⟨cost,zero,_⟩ := certified sh
  have h := exits (source p) (Deck.startLow p x)
  have e : (exitReg both p).1 = Duplex.finish machine (Deck.startLow p x) (source p) := by
    rewrite [both,(Rotor.preserve machine p).1,exitReg,Deck.exact_turn sh]
    rfl
  rw [e]
  constructor
  · rw [h.2.1]
    exact cost
  · rw [h.2.2 3]
    exact zero

/-- One native program, valid on all designated inputs. The whole
secondary tape is passed through untouched. Rejection outside this
shape remains local and supplies no general composite verdict. -/
theorem assembled {k : ℕ} (K : Code k) (go : Deck.Driver × Rotor.State → Fin (k+1)) :
    ∃ h : ℕ, ∃ P : Code h, ∀ n : ℕ,
      (∀ j Q, Arithmetic.Domain n j Q → ∃ p x, Shape n p x ∧ p.length=j ∧
        Arithmetic.dataQ (Duplex.projectB (bTape both p))=Q ∧
        (bTape both p).length=9*j ∧
        readWn (bTape both p) = 2^(n.size+4)%n ∧
        val (Rotor.readWp (bTape both p)) = 2^(n.size+4)%(2^j-1) ∧
        price (exitReg both p).1.2.1 = (2:ℤ)^(n.size+4)/(n:ℤ) ∧
        signed ((exitReg both p).1.2.2 3)=0 ∧
        (exitReg both p).2.2=(middle both p).2.2 ∧
        ∀ (mode : Bool) (extra : Bits) (u : ℕ),
          run h P mode n extra u =
          evolve K mode (u-(n.size+45*j+8)) (go (exitReg both p))
            [] extra [] (bTape both p) []) ∧
      ((¬∃ j Q, Arithmetic.Domain n j Q) → ∃ d, 1 ≤ d ∧ d ≤ 9*n.size+7 ∧
        ∀ (mode : Bool) (extra : Bits) (u : ℕ),
          run h P mode n extra u =
            if d ≤ u then (if mode && !extra.isEmpty then none else some (false,[]))
            else none) := by
  classical
  let : Fintype Deck.Bank := Codec.finiteBank Deck.Key
  obtain ⟨h,P,main⟩ := Rotor.scheduled machine K go
  refine ⟨h,P,fun n => ⟨?_,(main n).2⟩⟩
  intro j Q dom
  obtain ⟨p,x,sh,hj,hq,len,aux,dry,_,_,ok⟩ := (main n).1 j Q dom
  obtain ⟨priceOk,null⟩ := final_trial sh
  exact ⟨p,x,sh,hj,hq,len,live sh,aux,priceOk,null,dry,ok⟩

end BitRace.Replay.ProbeCold.Residue
