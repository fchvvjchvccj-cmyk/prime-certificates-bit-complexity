import BitRace.Replay.StretchPairedComplete

/-!
Only a prime-input density estimate. F divides p-1, H divides p+1.
The inputs are four independent uniform residues, not four field generators.
The row tests assume the prime factors of the chosen F and H are available.
Their direct count is four top powers and at most two drops per side-label.
No test on composite inputs and no runtime bound is inferred from this.
The union bound adapts tools/e0a/MultiDensity from research snapshot
R0005 to intervals of exponent indices.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed

open Finset

variable {n p F H N m q k : ℕ} {Q : Finset ℕ}

def misses (m q : ℕ) := (Icc 1 m).filter (fun i => q ∣ i)
def bad (m q : ℕ) := misses m q ×ˢ misses m q
def pool (m : ℕ) (Q : Finset ℕ) := (Icc 1 m ×ˢ Icc 1 m) \ Q.biUnion (bad m)

theorem oneMiss (hq : 0 < q) : (misses m q).card ≤ m/q := by
  have sub : misses m q ⊆ (Icc 1 (m/q)).image (q * ·) := by
    intro i hi
    obtain ⟨e,d⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Icc.mp e
    obtain ⟨j,rfl⟩ := d
    refine mem_image.mpr ⟨j,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
    · by_contra! small
      rw [Nat.lt_one_iff.mp small,mul_zero] at lo
      omega
    · exact (Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm])
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem square (hq : 0 < q) : q^2 * (bad m q).card ≤ m^2 := by
  rw [bad,card_product,← sq,← mul_pow]
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left q (oneMiss hq)).trans
    (Nat.mul_div_le _ _)) _

theorem oddSum (pos : 0 < m) (hk : 2 ≤ k)
    (ok : ∀ q ∈ Q, k ≤ q ∧ Odd q) :
    2*(k-1)*(∑ q ∈ Q, (bad m q).card) < m^2 := by
  induction Q using Finset.induction_on_min generalizing k with
  | empty =>
    simp only [sum_empty,mul_zero]
    exact pow_pos pos _
  | insert q Q lt ih =>
    obtain ⟨l,odd⟩ := ok q (mem_insert_self _ _)
    have tail := ih (k := q+2) (by omega) (by
      intro r hr
      obtain ⟨_,o⟩ := ok r (mem_insert_of_mem hr)
      have := lt r hr
      have := Nat.odd_iff.mp o
      have := Nat.odd_iff.mp odd
      exact ⟨by omega,o⟩)
    rw [show q+2-1=q+1 by omega] at tail
    rw [sum_insert (fun t => (lt q t).false)]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.sub_le_sub_right l 1))) ?_
    have head := square (m := m) (show 0 < q by omega)
    generalize (bad m q).card = B at head ⊢
    generalize (∑ u ∈ Q, (bad m u).card) = T at tail ⊢
    generalize m^2 = R at *
    have h : (q-1)*(q+1) ≤ q^2 := by
      rw [mul_comm,← Nat.sq_sub_sq]
      exact Nat.sub_le _ _
    have a := (Nat.mul_le_mul_right B h).trans head
    have z := Nat.mul_lt_mul_of_pos_left tail (by omega : 0 < q-1)
    apply Nat.lt_of_mul_lt_mul_left (a := q+1)
    nlinarith only [a,z,congrArg (fun t => t*R) (Nat.sub_add_cancel (by omega : 1 ≤ q))]

theorem majority (pos : 0 < m) (ok : ∀ q ∈ Q, Nat.Prime q) :
    m^2 < 2*(pool m Q).card := by
  have odd := oddSum (Q := Q.erase 2) pos (by decide : 2 ≤ 3) (by
    intro q h
    obtain ⟨ne,t⟩ := mem_erase.mp h
    have pr := ok q t
    have := pr.two_le
    exact ⟨by omega,pr.odd_of_ne_two ne⟩)
  have h : 2*(∑ q ∈ Q, (bad m q).card) < m^2 := by
    by_cases b : 2 ∈ Q
    · rw [← sum_erase_add _ _ b]
      have := square (m := m) (by decide : 0 < 2)
      omega
    rw [erase_eq_of_notMem b] at odd
    omega
  have v := card_biUnion_le (s := Q) (t := bad m)
  have sub : Q.biUnion (bad m) ⊆ Icc 1 m ×ˢ Icc 1 m := by
    intro z hz
    obtain ⟨q,_,e⟩ := mem_biUnion.mp hz
    exact mem_product.mpr ⟨(mem_filter.mp (mem_product.mp e).1).1,
      (mem_filter.mp (mem_product.mp e).2).1⟩
  have count := card_sdiff_add_card_eq_card sub
  rw [card_product,← sq,show (Icc 1 m).card=m by simp] at count
  unfold pool
  omega

/-- These are precisely per-label tests, not the final common-prime certificate. -/
def Ready {A : Type*} (N R : ℕ) (hit : A → ℕ → Prop) (z : A × A) :=
  hit z.1 N ∧ hit z.2 N ∧ ∀ q ∈ R.primeFactors, ¬hit z.1 (N/q) ∨ ¬hit z.2 (N/q)

theorem push {A : Type*} {R : ℕ} (pos : 0 < m) (height : 0 < N) (d : R ∣ N)
    (hit : A → ℕ → Prop) (f : ℕ → A)
    (inj : Set.InjOn f (Icc 1 m : Finset ℕ))
    (test : ∀ i j : ℕ, hit (f i) j ↔ N ∣ i*j) :
    ∃ S : Finset (A × A), m^2 < 2*S.card ∧ ∀ z ∈ S, Ready N R hit z := by
  classical
  let g : ℕ × ℕ → A × A := fun w => (f w.1,f w.2)
  let B := pool m R.primeFactors
  have stay (w) (h : w ∈ B) := mem_product.mp (mem_sdiff.mp h).1
  have gi : Set.InjOn g B := by
    intro a ha b hb e
    exact Prod.ext (inj (stay a ha).1 (stay b hb).1 (congrArg Prod.fst e))
      (inj (stay a ha).2 (stay b hb).2 (congrArg Prod.snd e))
  refine ⟨B.image g,?_,?_⟩
  · rw [card_image_of_injOn gi]
    exact majority pos (fun _ h => (Nat.mem_primeFactors.mp h).1)
  intro z h
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  refine ⟨(test _ _).mpr (dvd_mul_left _ _),(test _ _).mpr (dvd_mul_left _ _),?_⟩
  intro q hq
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
  have dn := dv.trans d
  have u := Nat.div_pos (Nat.le_of_dvd height dn) pr.pos
  have drop (i : ℕ) (z : hit (f i) (N/q)) : q ∣ i := by
    apply Nat.dvd_of_mul_dvd_mul_right u
    rw [Nat.mul_div_cancel' dn]
    exact (test _ _).mp z
  by_cases a : hit (f w.1) (N/q)
  · right
    intro b
    apply (mem_sdiff.mp hw).2
    exact mem_biUnion.mpr ⟨q,hq,mem_product.mpr
      ⟨mem_filter.mpr ⟨(stay w hw).1,drop _ a⟩,mem_filter.mpr ⟨(stay w hw).2,drop _ b⟩⟩⟩
  · exact Or.inl a

theorem uniqueExp {K : Type*} [Monoid K] {x : K} (o : orderOf x = N)
    (cap : m ≤ N) {i j : ℕ} (hi : i ∈ Icc 1 m) (hj : j ∈ Icc 1 m)
    (e : x^i=x^j) : i=j := by
  obtain ⟨l,t⟩ := mem_Icc.mp hi
  obtain ⟨a,b⟩ := mem_Icc.mp hj
  have fin : IsOfFinOrder x := orderOf_pos_iff.mp (by omega)
  have eq := fin.pow_eq_pow_iff_modEq.mp e
  rw [o] at eq
  have low : i-1 ≡ j-1 [MOD N] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    rwa [Nat.sub_add_cancel l,Nat.sub_add_cancel a]
  have := low.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem minus (hp : p.Prime) (l : F ∣ p-1) :
    ∃ S : Finset (ZMod p × ZMod p), (p-1)^2 < 2*S.card ∧
      ∀ z ∈ S, Ready (p-1) F (fun a i => a^i = 1) z := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,h⟩ := elementOfOrder (L := ZMod p) (R := p-1)
    (by apply dvd_of_eq; rw [Nat.card_eq_fintype_card,ZMod.card_units])
  have pos : 0 < p-1 := by have := hp.one_lt; omega
  apply push pos pos l _ (fun i => x^i)
  · exact fun _ hi _ hj e => uniqueExp h le_rfl hi hj e
  · intro i j
    change (x^i)^j=1 ↔ p-1 ∣ i*j
    rw [← pow_mul,← h,orderOf_dvd_iff_pow_eq_one]

theorem traceCollision {L : Type*} [Field L] {x y : L} (u : x ≠ 0) (v : y ≠ 0)
    (h : x+x⁻¹=y+y⁻¹) : x=y ∨ x*y=1 := by
  have z : (x-y)*(x*y-1)=0 := by
    linear_combination x*y*h - y*(mul_inv_cancel₀ u) + x*(mul_inv_cancel₀ v)
  exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp

/-- One representative from each inverse-pair, using a common norm-one group. -/
theorem plus (hp : p.Prime) (r : H ∣ p+1) :
    ∃ S : Finset (ZMod p × ZMod p), ((p+1)/2)^2 < 2*S.card ∧
      ∀ z ∈ S, Ready (p+1) H (fun t i => D t i = 2) z := by
  let : Fact p.Prime := ⟨hp⟩
  let L := GaloisField p 2
  have card : Nat.card Lˣ = (p+1)*(p-1) := by
    rw [Nat.card_units,GaloisField.card p 2 (by decide)]
    simpa only [one_pow] using Nat.sq_sub_sq p 1
  obtain ⟨x,h⟩ := elementOfOrder (L := L) (R := p+1) (by rw [card]; exact dvd_mul_right _ _)
  have top : x^(p+1) = 1 := h ▸ pow_orderOf_eq_one x
  have nz : x ≠ 0 := by
    intro z
    rw [z,zero_pow (Nat.succ_ne_zero p)] at top
    exact zero_ne_one top
  have xp : x^p = x⁻¹ := by
    apply mul_right_cancel₀ nz
    rw [← pow_succ,top,inv_mul_cancel₀ nz]
  have stable : (x+x⁻¹)^p = x+x⁻¹ := by
    rw [add_pow_char,inv_pow,xp,inv_inv,add_comm]
  obtain ⟨k,hk⟩ := (mem_bot_iff_intCast p L).mp
    ((Subfield.mem_bot_iff_pow_eq_self L p).mpr stable)
  let f := algebraMap (ZMod p) L
  let t : ℕ → ZMod p := D (k : ZMod p)
  have image (i : ℕ) : f (t i) = x^i+(x^i)⁻¹ := by
    unfold t
    rw [mapD,map_intCast,hk,traceD (mul_inv_cancel₀ nz),inv_pow]
  have pos := hp.one_lt
  apply push (by omega : 0 < (p+1)/2) (by omega) r _ t
  · intro i hi j hj e
    have a := congrArg f e
    rw [image,image] at a
    rcases traceCollision (pow_ne_zero i nz) (pow_ne_zero j nz) a with b|b
    · exact uniqueExp h (by omega) hi hj b
    rw [← pow_add] at b
    have u := orderOf_dvd_of_pow_eq_one b
    rw [h] at u
    obtain ⟨il,ir⟩ := mem_Icc.mp hi
    obtain ⟨jl,jr⟩ := mem_Icc.mp hj
    have := Nat.le_of_dvd (by omega : 0 < i+j) u
    omega
  intro i j
  change D (t i) j = 2 ↔ p+1 ∣ i*j
  have v : f (D (t i) j) = 2 ↔ x^(i*j) = 1 := by
    rw [mapD,image,← rootTest (mul_inv_cancel₀ (pow_ne_zero i nz)),pow_mul]
  have two : f (2 : ZMod p) = 2 := by rw [map_ofNat]
  rw [← h,orderOf_dvd_iff_pow_eq_one,← v]
  exact ⟨fun e => (congrArg f e).trans two,fun e => f.injective (e.trans two.symm)⟩

/-- The two rows can be evaluated on ordinary residues; no field sampling is used. -/
theorem density (hp : p.Prime) (odd : Odd p) (l : F ∣ p-1) (r : H ∣ p+1) :
    ∃ S : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)), p^4 < 21*S.card ∧
      ∀ z ∈ S, Ready (p-1) F (fun a i => a^i = 1) z.1 ∧
        Ready (p+1) H (fun t i => D t i = 2) z.2 := by
  obtain ⟨A,ha,left⟩ := minus hp l
  obtain ⟨B,hb,right⟩ := plus hp r
  refine ⟨A ×ˢ B,?_,fun _ hz => ⟨left _ (mem_product.mp hz).1,right _ (mem_product.mp hz).2⟩⟩
  rw [card_product]
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp odd; omega
  have eq : 2*(((p+1)/2)*(p-1)) = p^2-1 := by
    rw [← mul_assoc,show 2*((p+1)/2)=p+1 by have := Nat.odd_iff.mp odd; omega,
      ← Nat.sq_sub_sq,one_pow]
  have nine : 9 ≤ p^2 := Nat.pow_le_pow_left hp3 2
  have cap : 4*p^2 ≤ 9*(((p+1)/2)*(p-1)) := by omega
  have u : 16*p^4 < 324*(A.card*B.card) := by
    calc
      16*p^4 = (4*p^2)^2 := by ring
      _ ≤ (9*(((p+1)/2)*(p-1)))^2 := Nat.pow_le_pow_left cap 2
      _ = 81*((p-1)^2*((p+1)/2)^2) := by ring
      _ < 81*((2*A.card)*(2*B.card)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt ha hb) (by decide)
      _ = 324*(A.card*B.card) := by ring
  omega

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed
