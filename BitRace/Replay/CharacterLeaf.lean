import BitRace.TransferRace

/-! Certify a square modulo every prime divisor by a short
integral norm equation. The denominator must be a unit. -/
namespace BitRace.PowerClass.Sign
open Polynomial
variable {n p : ℕ} {D : ℤ}

structure Pair where
  u : ℤ
  v : ℤ
  k : ℤ

def Verified (n : ℕ) (D : ℤ) (w : Pair) :=
  w.u.natAbs ≤ n.sqrt ∧ w.v.natAbs ≤ n.sqrt ∧ w.k.natAbs ≤ 1+D.natAbs ∧
  n.Coprime w.v.natAbs ∧ w.u^2-D*w.v^2 = n*w.k

theorem square {w : Pair} (hp : p.Prime) (dv : p ∣ n) (ok : Verified n D w) :
    IsSquare (D:ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,_,_,cop,eq⟩ := ok
  have nz : (w.v:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
    exact hp.coprime_iff_not_dvd.mp (cop.of_dvd_left dv)
  have cast := congrArg (fun x : ℤ => (x:ZMod p)) eq
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff _ _).mpr dv,zero_mul,sub_eq_zero] at cast
  refine ⟨(w.u:ZMod p)/w.v,?_⟩
  rw [← pow_two,div_pow,cast,mul_div_cancel_right₀ _ (pow_ne_zero 2 nz)]

theorem allowed {u v k : ℤ} (pos : 0 < p)
    (first : u.natAbs ≤ p.sqrt) (last : v.natAbs ≤ p.sqrt)
    (eq : u^2 - D*v^2 = (p:ℤ)*k) : k.natAbs ≤ 1+D.natAbs := by
  have a : u.natAbs^2 ≤ p := (Nat.pow_le_pow_left first 2).trans (by
    rw [pow_two];exact Nat.sqrt_le _)
  have b : v.natAbs^2 ≤ p := (Nat.pow_le_pow_left last 2).trans (by
    rw [pow_two];exact Nat.sqrt_le _)
  have up := Int.natAbs_sub_le (u^2) (D*v^2)
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow] at up
  apply le_of_mul_le_mul_left _ pos
  exact up.trans (by rw [mul_add,mul_one,mul_comm p D.natAbs]
                     exact Nat.add_le_add a (Nat.mul_le_mul_left _ b))

theorem make (hp : p.Prime) (sq : IsSquare (D:ZMod p)) :
    ∃ w, Verified p D w := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := sq
  obtain ⟨a,b,lo,hi,nz,hit⟩ := LocalNorm.lattice z
    (H := p.sqrt+1) (by rw [pow_two];exact Nat.lt_succ_sqrt p) (Nat.sqrt_lt_self hp.one_lt)
  have cop : p.Coprime a.natAbs := hp.coprime_iff_not_dvd.mpr (by
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact nz)
  have dvd : (p:ℤ) ∣ b^2-D*a^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_pow,
      Int.cast_pow,hz]
    rw [show (b:ZMod p) = -(a*z) by linear_combination hit]
    ring
  obtain ⟨k,e⟩ := dvd
  exact ⟨⟨b,a,k⟩,Nat.le_of_lt_succ hi,Nat.le_of_lt_succ lo,
    allowed hp.pos (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ lo) e,cop,e⟩

end BitRace.PowerClass.Sign


/-! Small quadratic characters on the auxiliary modulus. An odd
divisor uses reciprocity with its signed discriminant. -/
namespace BitRace.PowerClass.Sign
variable {n h q k p x y i j : ℕ} {D E : ℤ} {w : Pair}

def signed (q : ℕ) := ZMod.χ₄ q * (q:ℤ)

def Supports (h : ℕ) (D : ℤ) :=
  4*D.natAbs ∣ h ∨ ∃ q : ℕ, Odd q ∧ q ∣ h ∧ D = signed q

theorem reciprocity (hq : Odd q) (hx : Odd x) :
    jacobiSym (signed q) x = jacobiSym x q := by
  rw [signed,jacobiSym.mul_left,jacobiSym.quadratic_reciprocity' hx hq]
  rfl

theorem Supports.agree (support : Supports h D) (hx : Odd x) (hy : Odd y)
    (eq : x ≡ y [MOD h]) : jacobiSym D x = jacobiSym D y := by
  rcases support with dv|⟨q,hq,dv,rfl⟩
  · rw [jacobiSym.mod_right D hx,jacobiSym.mod_right D hy]
    exact congrArg (jacobiSym D) (eq.of_dvd dv)
  · rw [reciprocity hq hx,reciprocity hq hy]
    exact jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (eq.of_dvd dv))

theorem not_negative (hp : p.Prime) (dv : p ∣ n) (ok : Verified n D w) :
    jacobiSym D p ≠ -1 := by
  let : Fact p.Prime := ⟨hp⟩
  exact fun h => ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp h (square hp dv ok)

theorem receipt (pr : n.Prime) (good : jacobiSym D n = 1) : ∃ w, Verified n D w := by
  let : Fact n.Prime := ⟨pr⟩
  exact make pr (ZMod.isSquare_of_jacobiSym_eq_one good)

theorem power_sign (hn : Odd n) (_hp : p.Prime) (dvd : p ∣ n) (tag : Supports h D)
    (neg : jacobiSym D n = -1) (cmp : p ≡ n^i [MOD h]) :
    jacobiSym D p = (-1:ℤ)^i := by
  rw [tag.agree (hn.of_dvd_nat dvd) (hn.pow : Odd (n^i)) cmp,jacobiSym.pow_right,neg]

theorem same_parity (hn : Odd n) (hp : p.Prime) (dvd : p ∣ n)
    (lh : Supports h D) (rh : Supports k E)
    (neg : jacobiSym D n = -1) (neg' : jacobiSym E n = -1)
    (l : p ≡ n^i [MOD h]) (r : p ≡ n^j [MOD k])
    (proof : Verified n (D*E) w) : i ≡ j [MOD 2] := by
  have e := not_negative hp dvd proof
  rw [jacobiSym.mul_left,power_sign hn hp dvd lh neg l,power_sign hn hp dvd rh neg' r,
    ← pow_add] at e
  have h : ¬ Odd (i+j) := fun o => e o.neg_one_pow
  rw [Nat.odd_iff] at h
  unfold Nat.ModEq
  omega

end BitRace.PowerClass.Sign


/-! A nontrivial character cuts the unit group exactly in half.
If the input generates that half, one square is the complete test. -/
namespace BitRace.PowerClass.Sign
open Finset
variable {n h p u : ℕ} {D : ℤ} {w : Pair}

structure Half (n h u : ℕ) (D : ℤ) : Prop where
  hi : 1 < h
  unit : n.Coprime h
  count : h.totient = 2*period n h
  support : Supports h D
  good : jacobiSym D n = 1
  other : u.Coprime h
  odd : Odd u
  negative : jacobiSym D u = -1

theorem Half.cut (d : Half n h u D) (hn : Odd n) (ok : Verified n D w) :
    Restricts n h := by
  obtain ⟨hi,cop,num,support,good,other,odd,neg⟩ := d
  refine ⟨hi,cop,?_⟩
  intro p hp dv
  let : NeZero h := ⟨by omega⟩
  let g := ZMod.unitOfCoprime n cop
  let v := ZMod.unitOfCoprime u other
  let z := ZMod.unitOfCoprime p (cop.of_dvd_left dv)
  let S := (range (period n h)).image (fun i : ℕ => g^i)
  let R := S.image (fun x => v*x)
  have size : S.card = period n h := by
    unfold S
    rw [card_image_of_injOn,card_range]
    intro i ha j hb e
    have l : i < orderOf g := (mem_range.mp ha).trans_eq (unit_period cop)
    have r : j < orderOf g := (mem_range.mp hb).trans_eq (unit_period cop)
    exact pow_injOn_Iio_orderOf (x := g) l r e
  have sizeR : R.card = S.card := card_image_of_injective _ (fun _ _ e => mul_left_cancel e)
  have opposite (i : ℕ) : jacobiSym D (u*n^i) = -1 := by
    rw [jacobiSym.mul_right' D (by obtain ⟨_,e⟩ := odd;omega : u ≠ 0)
      (by obtain ⟨_,e⟩ := (hn.pow : Odd (n^i));omega : n^i ≠ 0),jacobiSym.pow_right,neg,good,one_pow,mul_one]
  have apart : Disjoint S R := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx,e⟩ := mem_image.mp hb
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have m := congrArg (fun t : (ZMod h)ˣ => (t : ZMod h)) e
    simp only [g,v,Units.val_mul,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,← Nat.cast_pow,
      ← Nat.cast_mul] at m
    have a := support.agree (odd.mul (hn.pow : Odd (n^j))) (hn.pow : Odd (n^i))
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp m)
    rw [opposite,jacobiSym.pow_right,good,one_pow] at a
    contradiction
  have all : S ∪ R = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,ZMod.card_units_eq_totient,card_union_of_disjoint apart,sizeR,size,num,two_mul]
  have hit : z ∈ S ∪ R := by rw [all];exact mem_univ _
  rcases mem_union.mp hit with yes|bad
  · obtain ⟨i,m,eq⟩ := mem_image.mp yes
    have e := congrArg (fun t : (ZMod h)ˣ => (t : ZMod h)) eq.symm
    simp only [z,g,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,← Nat.cast_pow] at e
    exact ⟨i,mem_range.mp m,(ZMod.natCast_eq_natCast_iff _ _ _).mp e⟩
  obtain ⟨x,hx,e⟩ := mem_image.mp bad
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have m := congrArg (fun t : (ZMod h)ˣ => (t : ZMod h)) e.symm
  simp only [z,g,v,Units.val_mul,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,← Nat.cast_pow,
    ← Nat.cast_mul] at m
  have eq := support.agree (hn.of_dvd_nat dv) (odd.mul (hn.pow : Odd (n^i)))
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp m)
  exact (not_negative hp dv ok (eq.trans (opposite i))).elim

theorem Half.available (d : Half n h u D) (hp : n.Prime) :
    ∃ w, Verified n D w := receipt hp d.good

end BitRace.PowerClass.Sign
