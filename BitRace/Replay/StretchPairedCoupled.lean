import BitRace.Replay.StretchPairedBinary

/-!
Reuse the two chart words on the ordinary side, with no independence claim
between the two groups. The count is by injection and subtraction of explicit
exceptional sets. For primes at least 1296 it retains more than one eighth of
the residue pairs, hence more than one thirty-second of the full word pairs.
This is not yet a two-stack coin loader or a bit cost bound.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Coupled

open Finset Chart Producer Binary

variable {p n q m : ℕ}

def ratio (s : ZMod n) := (s-2)*(s+2)⁻¹

def dual (z : ZMod n × ZMod n) : Seeds n := ((ratio z.1,z.2),z)

theorem two [Fact p.Prime] (odd : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro e
  have d : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using e)
  have h := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp d
  have := Nat.odd_iff.mp odd
  omega

theorem regular {s : ZMod n} (rs : s^2 ≠ 4) : (s-2)*(s+2) ≠ 0 := by
  intro h
  apply rs
  linear_combination h

theorem ratioEq [Fact p.Prime] {s : ZMod p} (rs : s^2 ≠ 4) :
    ratio s*(s+2)=s-2 := by
  rw [ratio,mul_assoc,inv_mul_cancel₀ (right_ne_zero_of_mul (regular rs)),mul_one]

theorem ratioNZ [Fact p.Prime] {s : ZMod p} (rs : s^2 ≠ 4) : ratio s ≠ 0 :=
  mul_ne_zero (left_ne_zero_of_mul (regular rs))
    (inv_ne_zero (right_ne_zero_of_mul (regular rs)))

theorem ratioInj [Fact p.Prime] (odd : Odd p) {s t : ZMod p} (rs : s^2 ≠ 4)
    (rt : t^2 ≠ 4) (e : ratio s=ratio t) : s=t := by
  have a := ratioEq rs
  have b := ratioEq rt
  rw [e] at a
  have eq : (2:ZMod p)*2*(s-t)=0 := by linear_combination (s+2)*b-(t+2)*a
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero (two odd) (two odd)))

/-- A square ratio would split the trace over the base field. Then both
roots are fixed by Frobenius, forcing the excluded discriminant zero. -/
theorem nonsquare [Fact p.Prime] (odd : Odd p) {s : ZMod p} (rs : s^2 ≠ 4)
    (top : D s (p+1) = 2) : (ratio s)^((p-1)/2) ≠ 1 := by
  intro hit
  have op := Nat.odd_iff.mp odd
  have ch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have eq := FiniteField.isSquare_iff ch (ratioNZ rs)
  rw [ZMod.card,show p/2=(p-1)/2 by omega] at eq
  obtain ⟨y,hy⟩ := eq.mpr hit
  let w := y*(s+2)
  have sqw : w^2=s^2-4 := by
    have a := ratioEq rs
    rw [hy] at a
    unfold w
    linear_combination (s+2)*a
  let x := (s+w)/2
  let z := (s-w)/2
  have nz := two odd
  have sum : x+z=s := by unfold x z; field_simp; ring
  have unit : x*z=1 := by unfold x z; field_simp; linear_combination -sqw
  rw [← sum,traceD unit,pow_succ,pow_succ,ZMod.pow_card,ZMod.pow_card] at top
  apply rs
  rw [← sum]
  linear_combination top + 2*unit

/-- The second raw preimage of an ordinary chart value. -/
theorem mirror [Fact p.Prime] {s u : ZMod p} (ok : Pass p (p+1) s u)
    (rv : (decode s u)^2 ≠ 4) :
    Pass p (p+1) s (-s-u) ∧ decode s (-s-u) = decode s u ∧ u ≠ -s-u := by
  have d : den s (-s-u)=den s u := by unfold den; ring
  have lift : decode s (-s-u) = decode s u := by unfold decode; rw [d]
  refine ⟨⟨ok.regular,by rw [d]; exact ok.guard,by rw [lift]; exact ok.tests⟩,lift,?_⟩
  intro fix
  have a : 2*u+s=0 := by linear_combination fix
  have b := relation ok
  have h : (decode s u+2)*den s u = 0 := by
    unfold den at b ⊢
    linear_combination b + (2*u+s)*a
  have nz : den s u ≠ 0 := by
    intro bad
    have v := ok.guard
    rw [bad,zero_mul] at v
    exact zero_ne_one v
  have neg := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_right nz)
  apply rv
  rw [neg]
  ring

theorem trim [Fact p.Prime] (S : Finset (ZMod p × ZMod p)) :
    S.card ≤ (S.filter fun z => z.1^2 ≠ 4 ∧ z.2^2 ≠ 4).card + 4*p := by
  let E : Finset (ZMod p) := {2,-2}
  let V : Finset (ZMod p) := univ
  have exc {a : ZMod p} (e : a^2=4) : a ∈ E := by
    have h : (a-2)*(a+2)=0 := by linear_combination e
    rcases mul_eq_zero.mp h with x|x
    · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp x))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (eq_neg_of_add_eq_zero_left x)))
  have cover : S ⊆ S.filter (fun z => z.1^2 ≠ 4 ∧ z.2^2 ≠ 4) ∪
      ((E ×ˢ V) ∪ (V ×ˢ E)) := by
    intro z h
    by_cases l : z.1^2=4
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_product.mpr ⟨exc l,mem_univ _⟩))))
    by_cases r : z.2^2=4
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_univ _,exc r⟩))))
    exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨h,l,r⟩))
  apply (card_le_card cover).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply (card_union_le _ _).trans
  have e : E.card ≤ 2 := card_le_two
  have v : V.card=p := by rw [show V=univ by rfl,card_univ,ZMod.card]
  rw [card_product,card_product,v,Nat.mul_comm p]
  have := Nat.mul_le_mul_right p e
  omega

theorem doubleChart (hp : p.Prime) (odd : Odd p) :
    ∃ T : Finset (ZMod p × ZMod p), p^2 < 4*T.card+32*p ∧
      ∀ z ∈ T, Pass p (p+1) z.1 z.2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨S,hS,all⟩ := plus hp dvd_rfl
  let R := S.filter fun z => z.1^2 ≠ 4 ∧ z.2^2 ≠ 4
  let T := (univ : Finset (ZMod p × ZMod p)).filter fun z => Pass p (p+1) z.1 z.2
  let f (v : ZMod p × ZMod p) := T.filter fun w => (w.1,decode w.1 w.2)=v
  have mass : ∀ v ∈ R, 2 ≤ (f v).card := by
    rintro ⟨s,v⟩ h
    obtain ⟨mem,rs,rv⟩ := mem_filter.mp h
    have t := all _ mem
    have nv : v ≠ 2 := by intro e; apply rv; change v^2=4; rw [e]; ring
    obtain ⟨u,gu,eq⟩ := transport odd rs nv t.1 t.2.1
    have good : Pass p (p+1) s u := ⟨rs,gu,by rw [eq]; exact t⟩
    obtain ⟨second,other,ne⟩ := mirror good (by rw [eq]; exact rv)
    apply one_lt_card.mpr
    exact ⟨(s,u),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,good⟩,Prod.ext rfl eq⟩,
      (s,-s-u),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,second⟩,Prod.ext rfl (other.trans eq)⟩,
      fun id => ne (congrArg Prod.snd id)⟩
  have dis : (R : Set _).PairwiseDisjoint f := by
    intro x _ y _ ne
    apply Finset.disjoint_left.mpr
    intro z hx hy
    exact ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have sub : R.biUnion f ⊆ T := by
    intro z hz
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hv).1
  have bound := (sum_le_sum mass).trans ((card_biUnion dis).symm.le.trans (card_le_card sub))
  rw [sum_const,smul_eq_mul] at bound
  have cost : S.card ≤ R.card+4*p := trim S
  have a : p+1 = 2*((p+1)/2) := by have := Nat.odd_iff.mp odd; omega
  have big : p^2 ≤ 4*(((p+1)/2)^2) := by
    calc
      p^2 ≤ (p+1)^2 := Nat.pow_le_pow_left (Nat.le_succ p) 2
      _ = (2*((p+1)/2))^2 := congrArg (fun i : ℕ => i^2) a
      _ = _ := by ring
  exact ⟨T,by omega,fun _ h => (mem_filter.mp h).2⟩

theorem exactFloor (pos : 0 < q) : (misses m q).card = m/q := by
  apply le_antisymm (oneMiss pos)
  have lift : Set.MapsTo (q*·) (Icc 1 (m/q) : Finset ℕ) (misses m q) := by
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pos lo,?_⟩,dvd_mul_right _ _⟩
    exact (Nat.mul_le_mul_left q hi).trans (Nat.mul_div_le m q)
  have h := card_le_card_of_injOn _ lift
    (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left pos e)
  simpa using h

theorem oddLoss (pos : 0 < m) {Q : Finset ℕ} (ok : ∀ q ∈ Q, 3 ≤ q ∧ Odd q) :
    72*(∑ q ∈ Q, (bad m q).card) < 17*m^2 := by
  have tail := oddSum (Q := Q.erase 3) pos (by decide : 2 ≤ 5) (by
    intro q h
    obtain ⟨ne,t⟩ := mem_erase.mp h
    obtain ⟨lo,o⟩ := ok q t
    have := Nat.odd_iff.mp o
    exact ⟨by omega,o⟩)
  by_cases b : 3 ∈ Q
  · rw [← sum_erase_add _ _ b]
    have := square (m := m) (by decide : 0 < 3)
    omega
  rw [erase_eq_of_notMem b] at tail
  omega

section Loss

variable [Fact p.Prime]

noncomputable def gaps (p : ℕ) [Fact p.Prime] (q : ℕ) :=
  Polynomial.nthRootsFinset ((p-1)/q/2) (-1 : ZMod p) ×ˢ
    Polynomial.nthRootsFinset ((p-1)/q) (1 : ZMod p)

noncomputable def lost (p : ℕ) [Fact p.Prime] :=
  ((p-1).primeFactors.erase 2).biUnion (gaps p)

theorem rootBound (i : ℕ) (a : ZMod p) : (Polynomial.nthRootsFinset i a).card ≤ i := by
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le (Polynomial.nthRoots i a)).trans (Polynomial.card_nthRoots i a)

theorem gapBound (p : ℕ) [Fact p.Prime] (pos : 0 < q) :
    2*(gaps p q).card ≤ (bad (p-1) q).card := by
  rw [gaps,bad,card_product,card_product,exactFloor pos,← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left 2 (rootBound _ _)).trans
    (Nat.mul_div_le _ _)) (rootBound _ _)

theorem lossBound (p : ℕ) [Fact p.Prime] : 144*(lost p).card < 17*p^2 := by
  let Q := (p-1).primeFactors.erase 2
  have pos : 0 < p-1 := by have := (Fact.out : p.Prime).one_lt; omega
  have e := oddLoss (Q := Q) pos (by
    intro q h
    obtain ⟨ne,t⟩ := mem_erase.mp h
    have pr := Nat.prime_of_mem_primeFactors t
    have := pr.two_le
    exact ⟨by omega,pr.odd_of_ne_two ne⟩)
  have h : 2*(∑ q ∈ Q, (gaps p q).card) ≤ ∑ q ∈ Q, (bad (p-1) q).card := by
    rw [mul_sum]
    exact sum_le_sum (fun _ a => gapBound p
      (Nat.prime_of_mem_primeFactors (mem_erase.mp a).2).pos)
  have z : (lost p).card ≤ ∑ q ∈ Q, (gaps p q).card := card_biUnion_le
  have := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
  omega

/-- For an odd label the first failed power has only a negative half-order
root available. The positive half would force a square ratio. -/
theorem negative (odd : Odd p) (oq : Odd q) (d : q ∣ p-1)
    {a : ZMod p} (ns : a^((p-1)/2) ≠ 1) (fail : a^((p-1)/q)=1) :
    2 ∣ (p-1)/q ∧ a^((p-1)/q/2)= -1 := by
  have ev : 2 ∣ p-1 := by have := Nat.odd_iff.mp odd; omega
  have half : 2 ∣ (p-1)/q := by
    have t : 2 ∣ q*((p-1)/q) := by rw [Nat.mul_div_cancel' d]; exact ev
    exact (Nat.prime_two.dvd_mul.mp t).resolve_left
      (fun e => Nat.not_even_iff_odd.mpr oq (even_iff_two_dvd.mpr e))
  have sqr : a^((p-1)/q/2)*a^((p-1)/q/2)=1 := by
    rw [← sq,← pow_mul,Nat.div_mul_cancel half,fail]
  refine ⟨half,(mul_self_eq_one_iff.mp sqr).resolve_left ?_⟩
  intro e
  have split : (p-1)/q/2*q=(p-1)/2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← mul_assoc,Nat.mul_div_cancel' half,Nat.div_mul_cancel d,Nat.mul_div_cancel' ev]
  apply ns
  rw [← split,pow_mul,e,one_pow]

theorem retained (odd : Odd p) {s u : ZMod p} (ok : Pass p (p+1) s u)
    (nz : u ≠ 0) (notBad : (ratio s,u) ∉ lost p) :
    Ready (p-1) (p-1) (fun t i => t^i=1) (ratio s,u) := by
  refine ⟨ZMod.pow_card_sub_one_eq_one (ratioNZ ok.regular),
    ZMod.pow_card_sub_one_eq_one nz,?_⟩
  intro q mem
  have r := nonsquare odd ok.regular ok.tests.1
  by_cases a : (ratio s)^((p-1)/q)=1
  · right
    intro b
    have ne : q ≠ 2 := by rintro rfl; exact r a
    obtain ⟨pr,d,nn⟩ := Nat.mem_primeFactors.mp mem
    have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nn) d) pr.pos
    obtain ⟨even,miss⟩ := negative odd (pr.odd_of_ne_two ne) d r a
    apply notBad
    refine mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨ne,mem⟩,mem_product.mpr ⟨?_,?_⟩⟩
    · exact (Polynomial.mem_nthRootsFinset
        (Nat.div_pos (Nat.le_of_dvd pos even) (by decide : 0 < 2)) _).mpr miss
    · exact (Polynomial.mem_nthRootsFinset pos _).mpr b
  · exact Or.inl a

end Loss

def check (n : ℕ) (z : ZMod n × ZMod n) := fastAccept n (dual z)

theorem secure {z : ZMod n × ZMod n} (ok : check n z = true) : n.Prime :=
  Binary.sound ok

theorem success (hp : p.Prime) (odd : Odd p) (big : 1296 ≤ p) :
    ∃ G : Finset (ZMod p × ZMod p), p^2 < 8*G.card ∧ ∀ z ∈ G, check p z = true := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨T,hT,all⟩ := doubleChart hp odd
  let f (z : ZMod p × ZMod p) := (ratio z.1,z.2)
  let G := T.filter fun z => z.2 ≠ 0 ∧ f z ∉ lost p
  let B := T.filter fun z => f z ∈ lost p
  let U : Finset (ZMod p × ZMod p) := univ ×ˢ {0}
  have u : U.card=p := by simp [U,ZMod.card]
  have sub : T ⊆ G ∪ (U ∪ B) := by
    intro z hz
    by_cases e : z.2=0
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl
        (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr e⟩))))
    by_cases t : f z ∈ lost p
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hz,t⟩))))
    exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hz,e,t⟩))
  have d : B.card ≤ (lost p).card := by
    apply card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2)
    intro z hz w hw e
    have first := congrArg Prod.fst e
    have second := congrArg Prod.snd e
    exact Prod.ext (ratioInj odd (all z (mem_filter.mp hz).1).regular
      (all w (mem_filter.mp hw).1).regular first) second
  have cap : T.card ≤ G.card+(p+(lost p).card) := by
    have c := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le U B) G.card))
    omega
  have cost : 1296*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p big
  have loss := lossBound p
  refine ⟨G,by omega,?_⟩
  intro z hz
  obtain ⟨t,e,g⟩ := mem_filter.mp hz
  have good := all z t
  apply (sameAccept _).mpr
  rw [accept,Bool.and_eq_true_iff,unitGate,decide_eq_true_eq,verifySpec]
  exact ⟨⟨good.regular,good.guard⟩,
    mint (z := dual z) hp odd dvd_rfl dvd_rfl (retained odd good e g) good⟩

abbrev TwoWords (n : ℕ) := Fin (2^n.size) × Fin (2^n.size)
def parse (n : ℕ) (w : TwoWords n) : ZMod n × ZMod n := (w.1.val,w.2.val)

theorem pairMass (hp : p.Prime) (odd : Odd p) (big : 1296 ≤ p) :
    ∃ W : Finset (TwoWords p), Fintype.card (TwoWords p) < 32*W.card ∧
      ∀ w ∈ W, check p (parse p w) = true := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨G,hg,all⟩ := success hp odd big
  let f (z : ZMod p × ZMod p) := (packed z.1,packed z.2)
  have e (z : ZMod p × ZMod p) : parse p (f z)=z := by
    rcases z with ⟨s,u⟩
    simp only [parse,f,packed,ZMod.natCast_zmod_val]
  have inj : Function.Injective f := Function.LeftInverse.injective e
  refine ⟨G.image f,?_,?_⟩
  · rw [card_image_of_injective _ inj,Fintype.card_prod,Fintype.card_fin,← sq]
    have b := Nat.size_pos.mpr hp.pos
    have n : 2^p.size ≤ 2*p := by
      calc
        _ = 2^(p.size-1+1) := by rw [Nat.sub_add_cancel b]
        _ = 2*2^(p.size-1) := by rw [pow_succ']
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_size.mp (by omega))
    have z := Nat.pow_le_pow_left n 2
    rw [mul_pow] at z
    omega
  intro w hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  rw [e]
  exact all z hz

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Coupled
