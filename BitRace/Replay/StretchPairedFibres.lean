import BitRace.Replay.StretchPairedOddWheel

/-!
Count all raw two-word tapes, including the zero residues. The bad field
set need not have independent coordinates. If M=2^b and d=M-p, its full
binary inverse image has size at most min(4B,2B+2d^2), where B is the
number of bad field pairs. Both bounds are needed near opposite endpoints.
The stronger conclusion is restricted to the odd-label wheel sector.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Fibres

open Finset Producer Coupled Intake

variable {n p : ℕ}

theorem half {b w d : ℕ} (bad : 4*b<p^2) (size : w ≤ 4*b)
    (both : w ≤ 2*b+2*d^2) : 2*w < (d+p)^2 := by
  by_cases h : 2*d≤p
  · have t := Nat.mul_le_mul_left d h
    nlinarith only [bad,both,t]
  have t := Nat.pow_le_pow_left (show 3*p≤2*(d+p) by omega) 2
  nlinarith only [bad,size,t]

section Word
variable [NeZero p]

def variants (x : ZMod p) : Finset (Fin (2^p.size)) := {packed x,Relay.upper x}

def box (v : ZMod p × ZMod p) := variants v.1 ×ˢ variants v.2

def twice (p : ℕ) [NeZero p] :=
  univ.filter (fun x : ZMod p => x.val+p < 2^p.size)

theorem width (p : ℕ) [NeZero p] : 2^p.size ≤ 2*p := by
  have b := Nat.size_pos.mpr (NeZero.pos p)
  calc
    _ = 2^(p.size-1+1) := by rw [Nat.sub_add_cancel b]
    _ = 2*2^(p.size-1) := by rw [pow_succ']
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_size.mp (by omega))

theorem inBox (i : Fin (2^p.size)) : i ∈ variants (i.val : ZMod p) := by
  rw [variants,mem_insert,mem_singleton]
  by_cases h : i.val < p
  · left
    apply Fin.ext
    exact (ZMod.val_natCast_of_lt h).symm
  right
  have a := width p
  have b := i.isLt
  have e : (i.val : ZMod p).val+p=i.val := by
    rw [ZMod.val_natCast,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Relay.upper,dite_eq_left (by rw [e];exact b)]
  exact Fin.ext e.symm

theorem alone {x : ZMod p} (h : x ∉ twice p) : (variants x).card = 1 := by
  have big : ¬ x.val+p < 2^p.size := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
  simp only [variants,Relay.upper,dite_eq_right big,insert_eq_of_mem (mem_singleton_self _),
    card_singleton]

theorem overlap (p : ℕ) [NeZero p] : (twice p).card ≤ 2^p.size-p := by
  have sub : (twice p).image ZMod.val ⊆ range (2^p.size-p) := by
    intro i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have := (mem_filter.mp hx).2
    exact mem_range.mpr (by omega)
  have t := card_le_card sub
  rwa [card_image_of_injective _ (ZMod.val_injective p),card_range] at t

theorem four (v : ZMod p × ZMod p) : (box v).card ≤ 4 := by
  rw [box,card_product]
  exact Nat.mul_le_mul (show (variants v.1).card ≤ 2 from card_le_two)
    (show (variants v.2).card ≤ 2 from card_le_two)

theorem two (v : ZMod p × ZMod p) :
    (box v).card ≤ 2 + if v ∈ twice p ×ˢ twice p then 2 else 0 := by
  split
  · exact four v
  next no =>
    rw [box,card_product,add_zero]
    by_cases h : v.1 ∈ twice p
    · have e : v.2 ∉ twice p := fun t => no (mem_product.mpr ⟨h,t⟩)
      rw [alone e,mul_one]
      exact card_le_two
    rw [alone h,one_mul]
    exact card_le_two

def shadow (B : Finset (ZMod p × ZMod p)) := B.biUnion box

theorem lifted (B : Finset (ZMod p × ZMod p)) :
    (shadow B).card ≤ 4*B.card ∧ (shadow B).card ≤ 2*B.card+2*(2^p.size-p)^2 := by
  have t : (shadow B).card ≤ ∑ v ∈ B, (box v).card := card_biUnion_le
  constructor
  · refine t.trans ((sum_le_sum (s := B) (fun v _ => four v)).trans ?_)
    simp only [sum_const,smul_eq_mul,mul_comm,le_refl]
  refine t.trans ((sum_le_sum (s := B) (fun v _ => two v)).trans ?_)
  have sizes : (B.filter (fun z => z ∈ twice p ×ˢ twice p)).card ≤ (2^p.size-p)^2 := by
    have sub : B.filter (fun z => z ∈ twice p ×ˢ twice p) ⊆ twice p ×ˢ twice p :=
      fun _ h => (mem_filter.mp h).2
    refine (card_le_card sub).trans ?_
    rw [card_product,← sq]
    exact Nat.pow_le_pow_left (overlap p) 2
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  omega

theorem avoid (B : Finset (ZMod p × ZMod p)) (small : 4*B.card < p^2) :
    ∃ W : Finset (TwoWords p), 2^(2*p.size) < 2*W.card ∧ ∀ w ∈ W, parse p w ∉ B := by
  obtain ⟨a,b⟩ := lifted B
  have few := half small a b
  rw [Nat.sub_add_cancel (Nat.lt_size_self p).le] at few
  refine ⟨univ \ shadow B,?_,?_⟩
  · have h := card_sdiff_add_card_eq_card (subset_univ (shadow B))
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,← sq] at h
    rw [two_mul,pow_add,← sq]
    omega
  intro w h bad
  exact (mem_sdiff.mp h).2 (mem_biUnion.mpr
    ⟨parse p w,bad,mem_product.mpr ⟨inBox w.1,inBox w.2⟩⟩)

end Word

section Field
variable [Fact p.Prime]

noncomputable def lost (p : ℕ) [Fact p.Prime] (q : ℕ) :=
  Polynomial.nthRootsFinset ((p-1)/q) (1 : ZMod p) ×ˢ
  Polynomial.nthRootsFinset ((p-1)/q) (1 : ZMod p)

noncomputable def zeros (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  ({0} ×ˢ univ) ∪ (univ ×ˢ {0})

noncomputable def badPairs (p : ℕ) [Fact p.Prime] :=
  zeros p ∪ ((p-1).primeFactors.erase 2).biUnion (lost p)

theorem small (large : 1296 ≤ p) : 4*(badPairs p).card < p^2 := by
  let Q := (p-1).primeFactors.erase 2
  have e := oddLoss (m := p-1) (Q := Q) (by omega) (by
    intro q h
    obtain ⟨ne,t⟩ := mem_erase.mp h
    have pr := Nat.prime_of_mem_primeFactors t
    have := pr.two_le
    exact ⟨by omega,pr.odd_of_ne_two ne⟩)
  have l : (Q.biUnion (lost p)).card ≤ ∑ q ∈ Q, (bad (p-1) q).card := by
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro q hq
    have pos := (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).pos
    rw [lost,bad,card_product,card_product,exactFloor pos]
    exact Nat.mul_le_mul (rootBound _ _) (rootBound _ _)
  have zv : (zeros p).card ≤ 2*p := by
    refine (card_union_le _ _).trans ?_
    rw [card_product,card_product,card_singleton,card_univ,ZMod.card,one_mul,mul_one,two_mul]
  have h : (badPairs p).card ≤ (zeros p).card+(Q.biUnion (lost p)).card := card_union_le _ _
  have pow := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
  have k : 1296*p≤p^2 := by rw [sq];exact Nat.mul_le_mul_right p large
  omega

theorem good {v : ZMod p × ZMod p} (ok : v ∉ badPairs p) (special : OddWheel.bypass p) :
    OddWheel.gate p ((p-1)/2) v=true := by
  have hp : p.Prime := Fact.out
  have odd := hp.odd_of_ne_two (by
    intro e
    have := special.1
    rw [e] at this
    exact (by decide : ¬ Nat.Coprime 2 210) this)
  have clean : v ∉ zeros p := fun t => ok (mem_union.mpr (.inl t))
  have x : v.1 ≠ 0 := fun z => clean (mem_union.mpr (.inl
    (mem_product.mpr ⟨mem_singleton.mpr z,mem_univ _⟩)))
  have y : v.2 ≠ 0 := fun z => clean (mem_union.mpr (.inr
    (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr z⟩)))
  rw [OddWheel.gate,decide_eq_true_eq,filter_eq_self]
  refine ⟨hp.one_lt,Nat.odd_iff.mp odd,Relay.full odd (ZMod.pow_card_sub_one_eq_one x),
    Relay.full odd (ZMod.pow_card_sub_one_eq_one y),.inl special,?_⟩
  intro q hq
  by_cases a : v.1^((p-1)/q) = 1
  · right
    intro b
    obtain ⟨pr,d,nn⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hq).2
    have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nn) d) pr.pos
    exact ok (mem_union.mpr (.inr (mem_biUnion.mpr ⟨q,hq,mem_product.mpr
      ⟨(Polynomial.mem_nthRootsFinset pos _).mpr a,(Polynomial.mem_nthRootsFinset pos _).mpr b⟩⟩)))
  exact .inl a

end Field

def verdict (n : ℕ) (z : Bits) :=
  if n<1296 then decide n.Prime else OddWheel.gate n ((n-1)/2) ((parts z).1,(parts z).2)

theorem extendsOld (n : ℕ) (z : Bits) (old : Relay.verdict n z=true) : verdict n z=true := by
  by_cases h : n<1296
  · rw [Relay.verdict,ite_eq_left h] at old
    rw [verdict,ite_eq_left h]
    exact old
  rw [Relay.verdict,ite_eq_right h] at old
  rw [verdict,ite_eq_right h]
  exact OddWheel.extendsOld _ _ old

theorem sound (n : ℕ) (z : Bits) (ok : verdict n z=true) : n.Prime := by
  rw [verdict] at ok
  split at ok
  · exact of_decide_eq_true ok
  exact OddWheel.sound ok

theorem quarter (hp : p.Prime) :
    ∃ W : Finset (TwoWords p), 2^(2*p.size) < 4*W.card ∧
      ∀ v ∈ W, verdict p (tape p v)=true := by
  obtain ⟨W,h,a⟩ := Relay.winning hp
  exact ⟨W,h,fun v t => extendsOld p _ (a v t)⟩

theorem majority (hp : p.Prime) (outside : p%32 ≠ 1) :
    ∃ W : Finset (TwoWords p), 2^(2*p.size) < 2*W.card ∧
      ∀ v ∈ W, verdict p (tape p v)=true := by
  by_cases low : p<1296
  · refine ⟨univ,?_,fun _ _ => by rw [verdict,ite_eq_left low,decide_eq_true_eq]; exact hp⟩
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,two_mul,pow_add]
    have := Nat.two_pow_pos p.size
    have := Nat.mul_pos this this
    omega
  let : Fact p.Prime := ⟨hp⟩
  have c := (Turn.primePass hp (by omega)).2
  have h : OddWheel.bypass p := ⟨c,by omega⟩
  obtain ⟨W,q,a⟩ := avoid (badPairs p) (small (by omega))
  refine ⟨W,q,?_⟩
  intro v hv
  rw [verdict,ite_eq_right low,(readback v).1]
  exact good (a v hv) h

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Fibres
