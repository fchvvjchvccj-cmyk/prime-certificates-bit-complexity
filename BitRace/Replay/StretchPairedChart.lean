import BitRace.Replay.StretchPairedSeed

/-!
Prime-side rational parametrization. The actual second seed is u, not a
second independent trace. The denominator is checked by multiplication,
also on composite inputs. No square root or extension element occurs in
decode, adjacent or joined. The finite recurrences are not a bit cost bound.
A composite input still needs the original single-trace terminal check.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Chart

open Finset

variable {n p F H A B N : ℕ}

def den (s u : ZMod n) := u^2+s*u+1
def decode (s u : ZMod n) := 2+(s^2-4)*(den s u)⁻¹
def adjacent (s u : ZMod n) := s+(s+u)*(decode s u-2)

structure Pass (n H : ℕ) (s u : ZMod n) : Prop where
  regular : s^2 ≠ 4
  guard : den s u * (den s u)⁻¹ = 1
  tests : Ready (n+1) H (fun t i => D t i = 2) (s,decode s u)

theorem relation {s u : ZMod n} (ok : Pass n H s u) :
    (decode s u-2)*den s u = s^2-4 := by
  unfold decode
  linear_combination (s^2-4)*ok.guard

section Generic

variable {K : Type*} [Field K] {x y r : K}

theorem splitDen (u : K) (nx : x ≠ 0) :
    u^2+(x+x⁻¹)*u+1 = (u+x)*(u+x⁻¹) := by
  linear_combination -(mul_inv_cancel₀ nx)

theorem relationOfCross (nx : x ≠ 0) (ny : y ≠ 0)
    (eq : (r+x⁻¹)*y = r+x) :
    (y+y⁻¹-2)*(r^2+(x+x⁻¹)*r+1) = (x+x⁻¹)^2-4 := by
  have a : (r+x⁻¹)*(y-1)=x-x⁻¹ := by linear_combination eq
  have b : (y+y⁻¹-2)*y=(y-1)^2 := by linear_combination mul_inv_cancel₀ ny
  rw [splitDen r nx,← eq]
  calc
    _ = (y+y⁻¹-2)*y*(r+x⁻¹)^2 := by ring
    _ = ((r+x⁻¹)*(y-1))^2 := by rw [b]; ring
    _ = _ := by rw [a]; linear_combination -4*(mul_inv_cancel₀ nx)

theorem adjacentOfCross (ny : y ≠ 0) (eq : (r+x⁻¹)*y=r+x) :
    (x+x⁻¹)+(x+x⁻¹+r)*(y+y⁻¹-2) = x*y+(x*y)⁻¹ := by
  have back : (r+x)*y⁻¹=r+x⁻¹ := by rw [← eq,mul_assoc,mul_inv_cancel₀ ny,mul_one]
  rw [mul_inv_rev]
  linear_combination eq + back

theorem frob {x : K} (nx : x ≠ 0) (top : x^(p+1)=1) : x^p=x⁻¹ := by
  apply mul_right_cancel₀ nx
  rw [← pow_succ,top,inv_mul_cancel₀ nx]

theorem crossFixed [Fact p.Prime] [CharP K p] (ny : y ≠ 0) (one : y ≠ 1)
    (a : x^p=x⁻¹) (b : y^p=y⁻¹) (eq : (r+x⁻¹)*y=r+x) : r^p=r := by
  have he := congrArg (fun z : K => z^p) eq
  change ((r+x⁻¹)*y)^p = (r+x)^p at he
  rw [mul_pow,add_pow_char,add_pow_char,inv_pow,a,b,inv_inv] at he
  have h : r^p+x = (r^p+x⁻¹)*y := by
    rw [← he,mul_assoc,inv_mul_cancel₀ ny,mul_one]
  apply mul_right_cancel₀ (sub_ne_zero.mpr one)
  linear_combination -h-eq

theorem readTrace [Fact p.Prime] (f : ZMod p →+* K) {t : ZMod p} (nx : x ≠ 0)
    (shape : f t = x+x⁻¹) (i : ℕ) : D t i = 2 ↔ x^i=1 := by
  rw [rootTest (mul_inv_cancel₀ nx),← shape,← mapD]
  have two : f (2 : ZMod p) = 2 := by rw [map_ofNat]
  exact ⟨fun e => (congrArg f e).trans two,fun e => f.injective (e.trans two.symm)⟩

end Generic

abbrev Ext (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

noncomputable abbrev up (p : ℕ) [Fact p.Prime] := algebraMap (ZMod p) (Ext p)

theorem liftTrace [Fact p.Prime] (odd : Odd p) {s : ZMod p} (top : D s (p+1)=2) :
    ∃ x : Ext p, x ≠ 0 ∧ up p s=x+x⁻¹ ∧ x^p=x⁻¹ := by
  have two : (2 : Ext p) ≠ 0 := by
    intro eq
    have d : p ∣ 2 := (CharP.cast_eq_zero_iff (Ext p) p 2).mp (by simpa using eq)
    have z := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp d
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (by rw [z]))
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((up p s)^2-4) (by decide : 0 < (2:ℕ))
  let x := (up p s+w)/2
  let z := (up p s-w)/2
  have eq : x+z=up p s := by unfold x z; field_simp; ring
  have unit : x*z=1 := by unfold x z; field_simp; linear_combination -hw
  have nx : x ≠ 0 := by intro e; rw [e,zero_mul] at unit; exact zero_ne_one unit
  have inv : x⁻¹=z := by apply mul_left_cancel₀ nx; rw [mul_inv_cancel₀ nx,unit]
  have sh : up p s=x+x⁻¹ := by rw [inv,eq]
  exact ⟨x,nx,sh,frob nx ((readTrace (up p) nx sh _).mp top)⟩

/-- Every nondegenerate pair of successful prime-field traces is in the chart. -/
theorem transport [Fact p.Prime] (odd : Odd p) {s v : ZMod p}
    (reg : s^2 ≠ 4) (exc : v ≠ 2) (st : D s (p+1)=2) (vt : D v (p+1)=2) :
    ∃ u : ZMod p, den s u * (den s u)⁻¹ = 1 ∧ decode s u = v := by
  obtain ⟨x,nx,sx,xp⟩ := liftTrace odd st
  obtain ⟨y,ny,vy,yp⟩ := liftTrace odd vt
  have one : y ≠ 1 := by
    intro e
    apply exc
    apply (up p).injective
    rw [vy,e,inv_one,map_ofNat]
    norm_num
  let r := (x-x⁻¹*y)/(y-1)
  have eq : (r+x⁻¹)*y=r+x := by
    have a : r*(y-1)=x-x⁻¹*y := div_mul_cancel₀ _ (sub_ne_zero.mpr one)
    linear_combination a
  have stable := crossFixed ny one xp yp eq
  obtain ⟨k,hk⟩ := (mem_bot_iff_intCast p (Ext p)).mp
    ((Subfield.mem_bot_iff_pow_eq_self (Ext p) p).mpr stable)
  let u : ZMod p := k
  have ur : up p u = r := by unfold u; rw [map_intCast,hk]
  have rel : (v-2)*den s u=s^2-4 := by
    apply (up p).injective
    simp only [den,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,sx,vy,ur]
    exact relationOfCross nx ny eq
  have nn : den s u ≠ 0 := by
    intro h
    rw [h,mul_zero] at rel
    exact reg (sub_eq_zero.mp rel.symm)
  refine ⟨u,mul_inv_cancel₀ nn,?_⟩
  rw [decode,← rel,mul_assoc,mul_inv_cancel₀ nn,mul_one]
  ring

theorem sameField [Fact p.Prime] (odd : Odd p) {s u : ZMod p} (ok : Pass p H s u) :
    ∃ x y : Ext p, x ≠ 0 ∧ y ≠ 0 ∧ x^p = x⁻¹ ∧ y^p = y⁻¹ ∧
      up p s=x+x⁻¹ ∧ up p (decode s u)=y+y⁻¹ ∧ up p (adjacent s u)=x*y+(x*y)⁻¹ := by
  obtain ⟨x,nx,sx,xp⟩ := liftTrace odd ok.tests.1
  let r := up p u
  have dn : up p (den s u) ≠ 0 := by
    intro z
    have h := congrArg (up p) ok.guard
    rw [map_mul,z,zero_mul,map_one] at h
    exact zero_ne_one h
  have shape : up p (den s u) = r^2+(x+x⁻¹)*r+1 := by
    simp only [den,map_add,map_pow,map_mul,map_one,sx,r]
  have pair : (r+x)*(r+x⁻¹) ≠ 0 := by rwa [← splitDen r nx,← shape]
  let y := (r+x)/(r+x⁻¹)
  have ny : y ≠ 0 := div_ne_zero (left_ne_zero_of_mul pair) (right_ne_zero_of_mul pair)
  have eq : (r+x⁻¹)*y=r+x := by rw [mul_comm]; exact div_mul_cancel₀ _ (right_ne_zero_of_mul pair)
  have vy : up p (decode s u) = y+y⁻¹ := by
    have h := congrArg (up p) (relation ok)
    simp only [map_mul,map_sub,map_pow,sx,map_ofNat,shape] at h
    rw [shape] at dn
    have e := mul_right_cancel₀ dn (h.trans (relationOfCross nx ny eq).symm)
    linear_combination e
  have yf := frob ny ((readTrace (up p) ny vy _).mp ok.tests.2.1)
  refine ⟨x,y,nx,ny,xp,yf,sx,vy,?_⟩
  simp only [adjacent,map_add,map_mul,map_sub,map_ofNat,sx,vy]
  exact adjacentOfCross ny eq

/-- A mixed trace recurrence over the original ring, not in an extension. -/
def swing {K : Type*} [CommRing K] (a b c : K) : ℕ → K
  | 0 => a
  | 1 => c
  | i+2 => b*swing a b c (i+1) - swing a b c i

theorem mapSwing {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (a b c : K) (i : ℕ) : f (swing a b c i) = swing (f a) (f b) (f c) i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [swing]
  | one => simp [swing]
  | more i ih jh => rw [swing,map_sub,map_mul,ih,jh,swing]

theorem swingTrace {K : Type*} [Field K] {x y : K} (ny : y ≠ 0) (j : ℕ) :
    swing (x+x⁻¹) (y+y⁻¹) (x*y+(x*y)⁻¹) j = x*y^j + (x*y^j)⁻¹ := by
  induction j using Nat.twoStepInduction with
  | zero => simp [swing]
  | one => simp [swing]
  | more j ih jh =>
    rw [swing,ih,jh]
    simp only [mul_inv_rev,← inv_pow,pow_succ]
    linear_combination (x*y^j + x⁻¹*(y⁻¹)^j)*(mul_inv_cancel₀ ny)

def joined (s u : ZMod n) (i j : ℕ) :=
  swing (D (decode s u) j) s (swing s (decode s u) (adjacent s u) j) i

theorem output [Fact p.Prime] {s u : ZMod p} {x y : Ext p} (nx : x ≠ 0) (ny : y ≠ 0)
    (sx : up p s=x+x⁻¹) (vy : up p (decode s u)=y+y⁻¹)
    (xy : up p (adjacent s u)=x*y+(x*y)⁻¹) (i j : ℕ) :
    up p (joined s u i j) = x^i*y^j+(x^i*y^j)⁻¹ := by
  rw [joined,mapSwing,mapSwing,mapD,sx,vy,xy,traceD (mul_inv_cancel₀ ny),inv_pow,
    swingTrace ny,mul_comm x (y^j),swingTrace nx,mul_comm (y^j) (x^i)]

theorem projection {K : Type*} [Monoid K] {x : K} (big : 0 < N) (d : A ∣ N)
    (top : x^N=1) (lower : ∀ q ∈ A.primeFactors, x^(N/q)≠1) :
    orderOf (x^(N/A))=A := by
  have pos := Nat.pos_of_dvd_of_pos d big
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rwa [← pow_mul,Nat.div_mul_cancel d]
  intro q hq qd
  rw [← pow_mul,← Nat.mul_div_assoc _ qd,Nat.div_mul_cancel d]
  exact lower q (hq.mem_primeFactors qd pos.ne')

/-- The same coprime partition argument applies to projected ordinary powers. -/
theorem jointOrder {K : Type*} [CommMonoid K] {x y : K} (big : 0 < N)
    (d : A*B ∣ N) (cp : A.Coprime B) (t : x^N=1) (u : y^N=1)
    (a : ∀ q ∈ A.primeFactors, x^(N/q)≠1) (b : ∀ q ∈ B.primeFactors, y^(N/q)≠1) :
    orderOf (x^(N/A)*y^(N/B))=A*B := by
  have l := projection big ((dvd_mul_right A B).trans d) t a
  have r := projection big ((dvd_mul_left B A).trans d) u b
  have z : Commute (x^(N/A)) (y^(N/B)) := Commute.all _ _
  have g : (orderOf (x^(N/A))).Coprime (orderOf (y^(N/B))) := by rwa [l,r]
  rw [z.orderOf_mul_eq_mul_orderOf_of_coprime g,l,r]

/-- A single verifiable trace, conditional only on assigning whole prime
powers to the two successful columns. -/
theorem exactJoin (hp : p.Prime) (odd : Odd p) {s u : ZMod p} (ok : Pass p H s u)
    (d : H ∣ p+1) (e : A*B=H) (cp : A.Coprime B)
    (a : ∀ q ∈ A.primeFactors, D s ((p+1)/q) ≠ 2)
    (b : ∀ q ∈ B.primeFactors, D (decode s u) ((p+1)/q) ≠ 2) (k : ℕ) :
    D (joined s u ((p+1)/A) ((p+1)/B)) k=2 ↔ H ∣ k := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,nx,ny,_,_,sx,vy,xy⟩ := sameField odd ok
  have ord := jointOrder (x := x) (y := y) (show 0 < p+1 by omega)
    (show A*B ∣ p+1 by rwa [e]) cp
    ((readTrace (up p) nx sx _).mp ok.tests.1)
    ((readTrace (up p) ny vy _).mp ok.tests.2.1)
    (fun q h z => a q h ((readTrace (up p) nx sx _).mpr z))
    (fun q h z => b q h ((readTrace (up p) ny vy _).mpr z))
  rw [e] at ord
  rw [readTrace (up p) (mul_ne_zero (pow_ne_zero _ nx) (pow_ne_zero _ ny)) (output nx ny sx vy xy ((p+1)/A) ((p+1)/B)),
    ← orderOf_dvd_iff_pow_eq_one,ord]

/-- We recalculate the mass on the raw chart, discarding the exceptional
traces rather than assuming that the rational second trace is uniform. -/
theorem chartMass (hp : p.Prime) (odd : Odd p) (big : 216 ≤ p) (r : H ∣ p+1) :
    ∃ T : Finset (ZMod p × ZMod p), p^2 < 9*T.card ∧ ∀ z ∈ T, Pass p H z.1 z.2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨S,hs,rows⟩ := plus hp r
  let T := (univ : Finset (ZMod p × ZMod p)).filter (fun z => Pass p H z.1 z.2)
  let g : ZMod p × ZMod p → ZMod p × ZMod p := fun z => (z.1,decode z.1 z.2)
  let U : Finset (ZMod p × ZMod p) := {2} ×ˢ univ
  let V : Finset (ZMod p × ZMod p) := {-2} ×ˢ univ
  let W : Finset (ZMod p × ZMod p) := univ ×ˢ {2}
  have cover : S ⊆ T.image g ∪ ((U ∪ V) ∪ W) := by
    intro z hz
    rw [mem_union]
    by_cases a : z.1 = 2
    · exact Or.inr (mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inl (mem_product.mpr ⟨mem_singleton.mpr a,mem_univ _⟩)))))
    by_cases b : z.1 = -2
    · exact Or.inr (mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inr (mem_product.mpr ⟨mem_singleton.mpr b,mem_univ _⟩)))))
    by_cases c : z.2 = 2
    · exact Or.inr (mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr c⟩)))
    have reg : z.1^2 ≠ 4 := by
      intro h
      have e : (z.1-2)*(z.1+2)=0 := by linear_combination h
      rcases mul_eq_zero.mp e with v|v
      · exact a (sub_eq_zero.mp v)
      · exact b (eq_neg_of_add_eq_zero_left v)
    have t := rows z hz
    obtain ⟨u,guard,lifted⟩ := transport odd reg c t.1 t.2.1
    have good : Pass p H z.1 u := ⟨reg,guard,by rw [lifted]; exact t⟩
    exact Or.inl (mem_image.mpr ⟨(z.1,u),mem_filter.mpr ⟨mem_univ _,good⟩,Prod.ext rfl lifted⟩)
  have loss : ((U ∪ V) ∪ W).card ≤ 3*p := by
    have cand := (card_union_le (U ∪ V) W).trans
      (Nat.add_le_add_right (card_union_le U V) W.card)
    simp only [U,V,W,card_product,card_singleton,card_univ,ZMod.card,one_mul,mul_one] at cand ⊢
    omega
  have cap := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le loss))
  refine ⟨T,?_,fun _ h => (mem_filter.mp h).2⟩
  have eq : (p+1)^2 = 4*(((p+1)/2)^2) := by
    have a : p+1 = 2*((p+1)/2) := by have := Nat.odd_iff.mp odd; omega
    calc
      _ = (2*((p+1)/2))^2 := congrArg (fun i : ℕ => i^2) a
      _ = _ := by ring
  have q : 216*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p big
  have cut : p^2 < 8*(T.card+3*p) := by
    calc
      p^2 ≤ 4*(((p+1)/2)^2) := (Nat.pow_le_pow_left (Nat.le_succ p) 2).trans_eq eq
      _ < 4*(2*S.card) := Nat.mul_lt_mul_of_pos_left hs (by decide)
      _ ≤ 4*(2*(T.card+3*p)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 cap)
      _ = _ := by ring
  omega

theorem rawMass (hp : p.Prime) (odd : Odd p) (big : 216 ≤ p) (l : F ∣ p-1) (r : H ∣ p+1) :
    ∃ S : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)), p^4 < 21*S.card ∧
      ∀ z ∈ S, Ready (p-1) F (fun a i => a^i = 1) z.1 ∧ Pass p H z.2.1 z.2.2 := by
  obtain ⟨L,hl,left⟩ := minus hp l
  obtain ⟨R,hr,right⟩ := chartMass hp odd big r
  refine ⟨L ×ˢ R,?_,fun _ hz => ⟨left _ (mem_product.mp hz).1,right _ (mem_product.mp hz).2⟩⟩
  rw [card_product]
  have cap : 3*p^2 < 7*L.card := by
    have b : 14*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
    have e := Nat.sub_add_cancel (by omega : 1 ≤ p)
    have t : p^2+1 = (p-1)^2+2*p := by
      calc
        _ = (p-1+1)^2+1 := by rw [e]
        _ = (p-1)^2+2*(p-1+1) := by ring
        _ = _ := by rw [e]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := 3)
  calc
    3*p^4 = (3*p^2)*p^2 := by ring
    _ < (7*L.card)*(9*R.card) := Nat.mul_lt_mul_of_lt_of_lt cap hr
    _ = _ := by ring

theorem wordEnvelope {c : ℕ} (hp : 0 < p) (mass : p^4 < 21*c) :
    (2^p.size)^4 < 336*c := by
  have b := Nat.size_pos.mpr hp
  have bound : 2^p.size ≤ 2*p := by
    calc
      _ = 2^(p.size-1+1) := by rw [Nat.sub_add_cancel b]
      _ = 2*2^(p.size-1) := by rw [pow_succ']
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_size.mp (by omega))
  calc
    _ ≤ (2*p)^4 := Nat.pow_le_pow_left bound _
    _ = 16*p^4 := by ring
    _ < 16*(21*c) := Nat.mul_lt_mul_of_pos_left mass (by decide)
    _ = _ := by ring

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Chart
