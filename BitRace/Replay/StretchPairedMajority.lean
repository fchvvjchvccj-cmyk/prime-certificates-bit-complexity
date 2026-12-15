import BitRace.Replay.StretchPairedSixteenth

/-!
Every prime has strict majority on all raw binary tapes, not just on
independent uniform field residues. On the upper branch the shorter power
is a prefix of the ordinary half-power: three further ring squarings.
Neither a table of the odd labels nor a bit cost is asserted here.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Majority

open Finset Replay Intake Producer Coupled

variable {n p q : ℕ}

def squareThree (x : ZMod n) :=
  let y := x*x
  let z := y*y
  z*z

theorem prefixPower (hi : (n-1)%32=0) (a : ZMod n) :
    squareThree (a^((n-1)/16)) = a^((n-1)/2) := by
  rw [show (n-1)/2=(n-1)/16*8 by omega,pow_mul]
  let x := a^((n-1)/16)
  have e : x^8=((x^2)^2)^2 :=
    (pow_mul x (2*2) 2).trans (congrArg (fun u : ZMod n => u^2) (pow_mul x 2 2))
  change squareThree x=x^8
  simp only [squareThree,e,sq]

section Field

variable [Fact p.Prime]

noncomputable def failures (p : ℕ) [Fact p.Prime] :=
  Fibres.badPairs p ∪ Fibres.lost p 16

theorem loss (pos : 0<q) : (Fibres.lost p q).card ≤ (bad (p-1) q).card := by
  rw [Fibres.lost,bad,card_product,card_product,exactFloor pos]
  exact Nat.mul_le_mul (rootBound _ _) (rootBound _ _)

theorem piece (large : 1296≤p) :
    4*(failures p).card < p^2 := by
  let Q := (p-1).primeFactors.erase 2
  have e := oddLoss (m := p-1) (Q := Q) (by omega) (by
    intro q h
    obtain ⟨ne,t⟩ := mem_erase.mp h
    have pr := Nat.prime_of_mem_primeFactors t
    have := pr.two_le
    exact ⟨by omega,pr.odd_of_ne_two ne⟩)
  have oddRows : (Q.biUnion (Fibres.lost p)).card ≤ ∑ q ∈ Q, (bad (p-1) q).card :=
    card_biUnion_le.trans (sum_le_sum (fun _ hq =>
      loss (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).pos))
  have extra := (Nat.mul_le_mul_left (16^2) (loss (p := p) (by decide : 0<16))).trans
    (square (by decide : 0<16))
  have strips : (Fibres.zeros p).card ≤ 2*p := by
    refine (card_union_le _ _).trans ?_
    rw [card_product,card_product,card_singleton,card_univ,ZMod.card,one_mul,mul_one,two_mul]
  have a : (Fibres.badPairs p).card ≤ (Fibres.zeros p).card+
      (Q.biUnion (Fibres.lost p)).card := card_union_le _ _
  have b : (failures p).card ≤ (Fibres.badPairs p).card+(Fibres.lost p 16).card := card_union_le _ _
  have pow := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
  have k : 1296*p≤p^2 := by rw [sq];exact Nat.mul_le_mul_right p large
  omega

theorem drop {v : ZMod p × ZMod p} (pos : 0<(p-1)/q) (ok : v ∉ Fibres.lost p q) :
    v.1^((p-1)/q) ≠ 1 ∨ v.2^((p-1)/q) ≠ 1 := by
  by_cases e : v.1^((p-1)/q) = 1
  · exact .inr (fun d => ok (mem_product.mpr
      ⟨(Polynomial.mem_nthRootsFinset pos _).mpr e,
       (Polynomial.mem_nthRootsFinset pos _).mpr d⟩))
  exact .inl e

theorem accept (large : 1296≤p) {v : ZMod p × ZMod p}
    (ok : v ∉ failures p) : Sixteenth.gate p v=true := by
  have hp : p.Prime := Fact.out
  have odd := hp.odd_of_ne_two (by omega)
  have good : v ∉ Fibres.badPairs p := fun h => ok (mem_union.mpr (.inl h))
  have clean : v ∉ Fibres.zeros p := fun t => good (mem_union.mpr (.inl t))
  have x : v.1 ≠ 0 := fun z => clean (mem_union.mpr (.inl
    (mem_product.mpr ⟨mem_singleton.mpr z,mem_univ _⟩)))
  have y : v.2 ≠ 0 := fun z => clean (mem_union.mpr (.inr
    (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr z⟩)))
  rw [Sixteenth.gate,decide_eq_true_eq,filter_eq_self]
  refine ⟨hp.one_lt,Nat.odd_iff.mp odd,(Turn.primePass hp large).2,
    Relay.full odd (ZMod.pow_card_sub_one_eq_one x),
    Relay.full odd (ZMod.pow_card_sub_one_eq_one y),.inr ?_,?_⟩
  · exact drop (by omega) (fun h => ok (mem_union.mpr (.inr h)))
  intro q hq
  obtain ⟨pr,d,nn⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hq).2
  exact drop (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nn) d) pr.pos)
    (fun h => good (mem_union.mpr (.inr (mem_biUnion.mpr ⟨q,hq,h⟩))))

end Field

def verdict (n : ℕ) (z : Bits) :=
  if n<1296 then decide n.Prime else Sixteenth.gate n ((parts z).1,(parts z).2)

theorem sound (n : ℕ) (z : Bits) (ok : verdict n z=true) : n.Prime := by
  rw [verdict] at ok
  split at ok
  · exact of_decide_eq_true ok
  exact Sixteenth.sound ok

theorem majority (hp : p.Prime) :
    ∃ W : Finset (TwoWords p), 2^(2*p.size) < 2*W.card ∧
      ∀ v ∈ W, verdict p (tape p v)=true := by
  by_cases low : p<1296
  · refine ⟨univ,?_,fun _ _ => by rw [verdict,ite_eq_left low,decide_eq_true_eq]; exact hp⟩
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,two_mul,pow_add]
    have := Nat.two_pow_pos p.size
    have := Nat.mul_pos this this
    omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨W,q,a⟩ := Fibres.avoid (failures p) (piece (by omega))
  refine ⟨W,q,?_⟩
  intro v hv
  rw [verdict,ite_eq_right low,(readback v).1]
  exact accept (by omega) (a v hv)

def raw (p : ℕ) := (feed p.bits (fun _ => .halt false)).leaves

theorem rawIff (p : ℕ) (z : Bits) : z ∈ raw p ↔ z.length=2*p.size := by
  rw [← Nat.size_eq_bits_len]
  constructor
  · exact fixed (T := fun _ => .halt false) (fun _ => rfl)
  intro len
  have f := (runPrefix p.bits z [] (fun _ => .halt false) len).1
  rw [List.append_nil] at f
  exact f.mpr (mem_singleton_self _)

theorem rawSize (p : ℕ) : (raw p).card=2^(2*p.size) := by
  have a : ∑ z ∈ raw p, weight z = 1 := (feed p.bits (fun _ => .halt false)).mass_one
  have u : ∀ z ∈ raw p, weight z=(1:ℚ)/2^(2*p.size) := fun z h => by
    rw [weight,(rawIff p z).mp h]
  rw [sum_congr rfl u,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_eq_iff (by positivity),one_mul] at a
  exact_mod_cast a

theorem allTapes (hp : p.Prime) :
    (raw p).card < 2*((raw p).filter fun z => verdict p z=true).card := by
  obtain ⟨W,count,all⟩ := majority hp
  have incl : W.image (tape p) ⊆ (raw p).filter fun z => verdict p z=true := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨(rawIff _ _).mpr (readback v).2,all v hv⟩
  have lower := card_le_card incl
  rw [card_image_of_injective W (distinct p)] at lower
  rw [rawSize]
  exact count.trans_le (Nat.mul_le_mul_left _ lower)

theorem mass (hp : p.Prime) : 1 < 2*(((raw p).filter fun z => verdict p z=true).sum weight) := by
  let G := (raw p).filter fun z => verdict p z=true
  have u : ∀ z ∈ G, weight z=(1:ℚ)/2^(2*p.size) := fun z h => by
    rw [weight,(rawIff p z).mp (mem_filter.mp h).1]
  change 1 < 2*(∑ z ∈ G, weight z)
  rw [sum_congr rfl u,sum_const,nsmul_eq_mul,← mul_assoc,← mul_div_assoc,mul_one,
    lt_div_iff₀ (by positivity),one_mul]
  have l := allTapes hp
  rw [rawSize] at l
  exact_mod_cast l

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Majority
