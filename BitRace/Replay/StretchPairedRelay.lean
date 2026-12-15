import BitRace.Replay.StretchPairedDirect

/-!
A new single-side verifier, NOT an equivalent rewriting of the dual test.
Credit: compare per-label witnesses in tools/e0a/MultiRows.lean and the
uniform team in the EF31 detector, research snapshot R0007.
Here two existing tape words serve directly, even on the sign label. The
entire predecessor support is required, with one common accumulator.
No successor labels, trace chart, inverse, assignment of primary blocks,
or final squarings are used. Three disjoint lifts of successful field pairs
give a lower bound directly on binary words, not on idealized field coins.
The cost of acquiring the support and executing the powers is still open.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Relay

open Finset Producer Coupled Intake Bank Divide

variable {n p : ℕ}

def pick (x y : ZMod n) := if x=1 then y-1 else x-1

theorem good (x y : ZMod n) : pick x y ≠ 0 ↔ x ≠ 1 ∨ y ≠ 1 := by
  by_cases h : x=1 <;> simp [pick,h,sub_eq_zero]

def drop (v : ZMod n × ZMod n) (q : ℕ) :=
  pick (v.1^((n-1)/q)) (v.2^((n-1)/q))

def accum (i : ℕ) (v : ZMod n × ZMod n) :=
  pick (v.1^i) (v.2^i) * ∏ q ∈ (n-1).primeFactors.erase 2, drop v q

def gate (n i : ℕ) (v : ZMod n × ZMod n) := decide
  (1<n ∧ n%2=1 ∧ (v.1^i=1 ∨ v.1^i= -1) ∧ (v.2^i=1 ∨ v.2^i= -1) ∧ accum i v ≠ 0)

theorem allRows (big : 1 < n) (odd : Odd n) (v : ZMod n × ZMod n) :
    accum ((n-1)/2) v = ∏ q ∈ (n-1).primeFactors, drop v q :=
  mul_prod_erase _ (drop v) (Signed.both big odd).1

theorem signs (odd : Odd n) {x : ZMod n}
    (a : x^((n-1)/2)=1 ∨ x^((n-1)/2)= -1) : x^(n-1)=1 := by
  rw [← Signed.topPower odd]
  rcases a with e | e <;> rw [e] <;> ring

theorem full [Fact n.Prime] (odd : Odd n) {x : ZMod n}
    (a : x^(n-1)=1) : x^((n-1)/2)=1 ∨ x^((n-1)/2)= -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [Signed.topPower odd,a,one_pow])

theorem force (big : 1 < n) (odd : Odd n) (v : ZMod n × ZMod n)
    (a : v.1^(n-1)=1) (b : v.2^(n-1)=1) (ok : accum ((n-1)/2) v ≠ 0) : n.Prime := by
  rw [allRows big odd] at ok
  refine Direct.decisive big ok ?_
  intro q h
  have f := dvd_prod_of_mem (drop v) h
  by_cases eq : v.1^((n-1)/q) = 1
  · refine ⟨v.2,b,?_⟩
    conv at f => lhs; unfold drop pick; rw [ite_eq_left eq]
    exact f
  · refine ⟨v.1,a,?_⟩
    conv at f => lhs; unfold drop pick; rw [ite_eq_right eq]
    exact f

theorem exactGate (n : ℕ) (v : ZMod n × ZMod n) :
    gate n ((n-1)/2) v = true ↔
      Odd n ∧ n.Prime ∧ Ready (n-1) (n-1) (fun x i => x^i=1) v := by
  rw [gate,decide_eq_true_eq]
  constructor
  · rintro ⟨big,h,sa,sb,nz⟩
    have odd := Nat.odd_iff.mpr h
    have a := signs odd sa
    have b := signs odd sb
    have hp := force big odd v a b nz
    let : Fact n.Prime := ⟨hp⟩
    rw [allRows big odd] at nz
    exact ⟨odd,hp,a,b,fun q hq => (good _ _).mp (prod_ne_zero_iff.mp nz q hq)⟩
  rintro ⟨odd,hp,a,b,c⟩
  let : Fact n.Prime := ⟨hp⟩
  refine ⟨hp.one_lt,Nat.odd_iff.mp odd,full odd a,full odd b,?_⟩
  rw [allRows hp.one_lt odd]
  exact prod_ne_zero_iff.mpr (fun q hq => (good _ _).mpr (c q hq))

def verdict (n : ℕ) (z : Bits) : Bool :=
  if n<1296 then decide n.Prime else gate n ((n-1)/2) ((parts z).1,(parts z).2)

theorem sound {z : Bits} (h : verdict n z=true) : n.Prime := by
  unfold verdict at h
  split at h
  · exact of_decide_eq_true h
  exact ((exactGate _ _).mp h).2.1

def fromRows (n : ℕ) (out : List Cell) :=
  gate n (digits Cell.ds out) (digits Cell.s out,digits Cell.u out)

theorem wired {z : Bits} {s : Debt} {r : Flow 0} {out : List Cell}
    (big : 1296 ≤ n) (g : Cut n z s r out) : fromRows n out = verdict n z := by
  have l : (n-1)/2=digits Cell.ds out := g.small.1
  have u : digits Cell.s out=(parts z).1 % n := congrArg Prod.fst g.coords
  have v : digits Cell.u out=(parts z).2 % n := congrArg Prod.snd g.coords
  rw [fromRows,← l,u,v,ZMod.natCast_mod,ZMod.natCast_mod,verdict,ite_eq_right (not_lt.mpr big)]

/-- Three lifts only: 00, 10 and 01. No independence assumption about good coordinates. -/
theorem estimate {m d s a b : ℕ} (big : 1296 ≤ p) (width : d+m=2*p)
    (mass : (p-1)^2 < 2*s) (u : s ≤ d^2+(a+b)) (v : s ≤ d*p+a) (w : s ≤ p*d+b) :
    m^2 < 4*(s+a+b) := by
  have B := Nat.mul_le_mul_left p big
  have P := congrArg (fun t : ℕ => t^2) (Nat.sub_add_cancel (by omega : 1 ≤ p))
  have E := congrArg (fun t : ℕ => t^2) width
  have D := congrArg (fun t : ℕ => d*t) width
  by_cases small : 3*m ≤ 4*p
  · have h := Nat.pow_le_pow_left small 2
    nlinarith only [big,Nat.sub_le p 1,B,P,h,mass,show 0≤a by omega,show 0≤b by omega]
  by_cases mid : p ≤ 3*d
  · have x := Nat.mul_le_mul_left d (show 3*d≤2*p by omega)
    have y := Nat.mul_le_mul_left p mid
    nlinarith only [big,Nat.sub_le p 1,B,P,E,D,x,y,mass,u]
  have x := Nat.mul_le_mul_left d (show 3*d≤p by omega)
  have y := Nat.mul_le_mul_left p (show 3*d≤p by omega)
  nlinarith only [big,Nat.sub_le p 1,B,P,E,D,x,y,mass,v,w]

section Lift

variable [NeZero p]

def upper (x : ZMod p) : Fin (2^p.size) :=
  if h : x.val+p < 2^p.size then ⟨x.val+p,h⟩ else packed x

theorem back (x : ZMod p) : ((upper x).val : ZMod p) = x := by
  unfold upper
  split <;> simp only [packed,Nat.cast_add,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val]

theorem high (x y : ZMod p) (h : y.val+p < 2^p.size) : packed x ≠ upper y := by
  intro e
  have a := congrArg Fin.val e
  rw [upper,dite_eq_left h] at a
  change x.val = y.val+p at a
  have := x.val_lt
  omega

def lowLow (v : ZMod p × ZMod p) := (packed v.1,packed v.2)
def hiLow (v : ZMod p × ZMod p) := (upper v.1,packed v.2)
def lowHi (v : ZMod p × ZMod p) := (packed v.1,upper v.2)

theorem recover (v : ZMod p × ZMod p) :
    parse p (lowLow v) = v ∧ parse p (hiLow v) = v ∧ parse p (lowHi v) = v := by
  simp only [parse,lowLow,hiLow,lowHi,packed,ZMod.natCast_zmod_val,back,Prod.mk.eta,
    and_self]

theorem count (S : Finset (ZMod p × ZMod p)) (mass : (p-1)^2 < 2*S.card)
    (big : 1296 ≤ p) :
    ∃ W : Finset (TwoWords p), (2^p.size)^2 < 4*W.card ∧ ∀ w ∈ W, parse p w ∈ S := by
  let m := 2^p.size
  let d := 2*p-m
  let T := univ.filter (fun x : ZMod p => m ≤ x.val+p)
  let A := S.filter (fun z => z.1.val+p < m)
  let B := S.filter (fun z => z.2.val+p < m)
  have wd : d+m=2*p := by
    have pos := Nat.size_pos.mpr (show 0<p by omega)
    apply Nat.sub_add_cancel
    calc
      m = 2^(p.size-1+1) := by rw [Nat.sub_add_cancel pos]
      _ = 2*2^(p.size-1) := by rw [pow_succ']
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_size.mp (by omega))
  have t : T.card ≤ d := by
    have sub : T.image ZMod.val ⊆ Ico (m-p) p := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      have := (mem_filter.mp hx).2
      exact mem_Ico.mpr ⟨by omega,x.val_lt⟩
    have h := card_le_card sub
    rw [card_image_of_injective _ (ZMod.val_injective p),Nat.card_Ico] at h
    have : p<m := Nat.lt_size_self _
    omega
  have l : S \ A ⊆ T ×ˢ univ := by
    intro z hz
    obtain ⟨h,ne⟩ := mem_sdiff.mp hz
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
    exact le_of_not_gt (fun e => ne (mem_filter.mpr ⟨h,e⟩))
  have r : S \ B ⊆ univ ×ˢ T := by
    intro z hz
    obtain ⟨h,ne⟩ := mem_sdiff.mp hz
    refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact le_of_not_gt (fun e => ne (mem_filter.mpr ⟨h,e⟩))
  have lr : S \ (A ∪ B) ⊆ T ×ˢ T := by
    intro z hz
    obtain ⟨h,ne⟩ := mem_sdiff.mp hz
    exact mem_product.mpr ⟨(mem_product.mp (l (mem_sdiff.mpr
      ⟨h,fun e => ne (mem_union.mpr (.inl e))⟩))).1,
      (mem_product.mp (r (mem_sdiff.mpr ⟨h,fun e => ne (mem_union.mpr (.inr e))⟩))).2⟩
  have u : S.card ≤ d^2+(A.card+B.card) := by
    refine card_le_card_sdiff_add_card.trans (Nat.add_le_add ?_ (card_union_le A B))
    refine (card_le_card lr).trans ?_
    rw [card_product,← sq]
    exact Nat.pow_le_pow_left t 2
  have v : S.card ≤ d*p+A.card := by
    refine card_le_card_sdiff_add_card.trans (Nat.add_le_add_right ?_ _)
    refine (card_le_card l).trans ?_
    rw [card_product,card_univ,ZMod.card]
    exact Nat.mul_le_mul_right _ t
  have w : S.card ≤ p*d+B.card := by
    refine card_le_card_sdiff_add_card.trans (Nat.add_le_add_right ?_ _)
    refine (card_le_card r).trans ?_
    rw [card_product,card_univ,ZMod.card]
    exact Nat.mul_le_mul_left _ t
  have d₁ : Disjoint (S.image lowLow) (A.image hiLow) := by
    apply disjoint_left.mpr
    intro z hz ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,e⟩ := mem_image.mp ha
    exact high x.1 y.1 (mem_filter.mp hy).2 (congrArg Prod.fst e.symm)
  have d₂ : Disjoint (S.image lowLow ∪ A.image hiLow) (B.image lowHi) := by
    apply disjoint_left.mpr
    intro z hz hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rcases mem_union.mp hz with e | e
    · obtain ⟨x,_,a⟩ := mem_image.mp e
      exact high x.2 y.2 (mem_filter.mp hy).2 (congrArg Prod.snd a)
    obtain ⟨x,_,a⟩ := mem_image.mp e
    exact high x.2 y.2 (mem_filter.mp hy).2 (congrArg Prod.snd a)
  have i₀ : Function.Injective (lowLow (p := p)) :=
    Function.LeftInverse.injective (show Function.LeftInverse (parse p) lowLow from fun x => (recover x).1)
  have i₁ : Function.Injective (hiLow (p := p)) :=
    Function.LeftInverse.injective (show Function.LeftInverse (parse p) hiLow from fun x => (recover x).2.1)
  have i₂ : Function.Injective (lowHi (p := p)) :=
    Function.LeftInverse.injective (show Function.LeftInverse (parse p) lowHi from fun x => (recover x).2.2)
  refine ⟨S.image lowLow ∪ A.image hiLow ∪ B.image lowHi,?_,?_⟩
  · rw [card_union_of_disjoint d₂,card_union_of_disjoint d₁,
      card_image_of_injective _ i₀,card_image_of_injective _ i₁,card_image_of_injective _ i₂]
    exact estimate big wd mass u v w
  intro z hz
  rcases mem_union.mp hz with ha | hb
  · rcases mem_union.mp ha with i | j
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp i
      rwa [(recover x).1]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp j
    rw [(recover x).2.1]
    exact (mem_filter.mp hx).1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  rw [(recover x).2.2]
  exact (mem_filter.mp hx).1

end Lift

theorem winning (hp : p.Prime) :
    ∃ W : Finset (TwoWords p), 2^(2*p.size)<4*W.card ∧
      ∀ v ∈ W, verdict p (tape p v)=true := by
  by_cases small : p < 1296
  · refine ⟨univ,?_,fun _ _ => by rw [verdict,ite_eq_left small,decide_eq_true_eq]; exact hp⟩
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,two_mul,pow_add]
    have := Nat.two_pow_pos p.size
    have := Nat.mul_pos this this
    omega
  have odd := hp.odd_of_ne_two (by omega)
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨S,mass,all⟩ := minus hp dvd_rfl
  obtain ⟨W,h,a⟩ := count S mass (by omega)
  rw [sq,← pow_add,← two_mul] at h
  refine ⟨W,h,?_⟩
  intro v hv
  rw [verdict,ite_eq_right small,(readback v).1,exactGate]
  exact ⟨odd,hp,all _ (a v hv)⟩

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Relay
