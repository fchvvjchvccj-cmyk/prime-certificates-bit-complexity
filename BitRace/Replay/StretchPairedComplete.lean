import BitRace.Replay.StretchPairedWindow
import Mathlib.FieldTheory.Finite.GaloisField

/-!
Arithmetic completeness only. Existence neither finds the witnesses nor
charges their computation, the factorization of F,H or the machine clock.
Cyclic projection and the norm-one trace follow the ideas of ForcePrime
and RacePlusParameters in R0005.
We descend via the Frobenius fixed subfield, with no search oracle.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow

variable {n p F H : ℕ}

theorem elementOfOrder {L : Type*} [Field L] [Finite L] {R : ℕ}
    (d : R ∣ Nat.card Lˣ) : ∃ x : L, orderOf x = R := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Lˣ)
  have h : orderOf (g : L) = Nat.card Lˣ := orderOf_units.trans hg
  exact ⟨_,orderOf_pow_orderOf_div (x := (g : L)) (by rw [h]; exact Nat.card_pos.ne')
    (by rwa [h])⟩

theorem leftExact (hp : p.Prime) (d : F ∣ p-1) :
    ∃ a : ZMod p, ∀ i : ℕ, a^i = 1 ↔ F ∣ i := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,h⟩ := elementOfOrder (L := ZMod p) (R := F)
    (by rw [Nat.card_eq_fintype_card,ZMod.card_units]; exact d)
  refine ⟨a,fun i => ?_⟩
  rw [← h,orderOf_dvd_iff_pow_eq_one]

/-- Every divisor of p+1 admits a trace detecting exactly its multiples. -/
theorem rightExact (hp : p.Prime) (d : H ∣ p+1) :
    ∃ t : ZMod p, ∀ i : ℕ, D t i = 2 ↔ H ∣ i := by
  let : Fact p.Prime := ⟨hp⟩
  let L := GaloisField p 2
  have card : Nat.card Lˣ = (p+1)*(p-1) := by
    rw [Nat.card_units,GaloisField.card p 2 (by decide)]
    simpa only [one_pow] using Nat.sq_sub_sq p 1
  obtain ⟨x,h⟩ := elementOfOrder (L := L) (R := H) (by rw [card]; exact d.trans (dvd_mul_right _ _))
  have top : x^(p+1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rwa [h])
  have nz : x ≠ 0 := by
    intro z
    rw [z,zero_pow (Nat.succ_ne_zero p)] at top
    exact zero_ne_one top
  have xp : x^p = x⁻¹ := by
    apply mul_right_cancel₀ nz
    rw [← pow_succ,top,inv_mul_cancel₀ nz]
  have stable : (x+x⁻¹)^p = x+x⁻¹ := by
    rw [add_pow_char,inv_pow,xp,inv_inv,add_comm]
  have sub := (Subfield.mem_bot_iff_pow_eq_self L p).mpr stable
  obtain ⟨k,hk⟩ := (mem_bot_iff_intCast p L).mp sub
  let f := algebraMap (ZMod p) L
  have image : f (k : ZMod p) = x+x⁻¹ := by rw [map_intCast,hk]
  refine ⟨(k : ZMod p),fun i => ?_⟩
  rw [← h,orderOf_dvd_iff_pow_eq_one,rootTest (mul_inv_cancel₀ nz),← image,← mapD]
  have two : f (2 : ZMod p) = 2 := by rw [map_ofNat]
  exact ⟨fun e => (congrArg f e).trans two,fun e => f.injective (e.trans two.symm)⟩

theorem properDrop {R q : ℕ} (mem : q ∈ R.primeFactors) : ¬ R ∣ R/q := by
  obtain ⟨hq,d,nz⟩ := Nat.mem_primeFactors.mp mem
  have pos := Nat.pos_of_ne_zero nz
  exact fun bad => (Nat.not_le_of_lt (Nat.div_lt_self pos hq.one_lt))
    (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd pos d) hq.pos) bad)

/-- No assumptions on factor distribution, including shared factors of F,H. -/
theorem witnesses (hp : p.Prime) (odd : Odd p) (l : F ∣ p-1) (r : H ∣ p+1) :
    ∃ a t : ZMod p, Certificate p F H a t := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := leftExact hp l
  obtain ⟨t,ht⟩ := rightExact hp r
  refine ⟨a,t,hp.one_lt,odd,l,r,(ha F).mpr dvd_rfl,(ht H).mpr dvd_rfl,
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr ?_)⟩
  intro i hi
  rcases i with q|q
  · have mem : q ∈ F.primeFactors := Finset.inl_mem_disjSum.mp hi
    change a^(F/q)-1 ≠ 0
    exact sub_ne_zero.mpr fun e => properDrop mem ((ha _).mp e)
  · have mem : q ∈ H.primeFactors := Finset.inr_mem_disjSum.mp hi
    change D t (H/q)-2 ≠ 0
    exact sub_ne_zero.mpr fun e => properDrop mem ((ht _).mp e)

/-- Only the two residues are charged here, not their producer or the tests. -/
theorem shortResidues (hp : p.Prime) (odd : Odd p) (l : F ∣ p-1) (r : H ∣ p+1) :
    ∃ a t : ℕ, a < p ∧ t < p ∧ a.size + t.size ≤ 2*p.size ∧
      Certificate p F H (a : ZMod p) (t : ZMod p) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a,t,c⟩ := witnesses hp odd l r
  have x := ZMod.val_lt a
  have y := ZMod.val_lt t
  refine ⟨a.val,t.val,x,y,?_,?_⟩
  · rw [two_mul]
    exact Nat.add_le_add (Nat.size_le_size x.le) (Nat.size_le_size y.le)
  · rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    exact c

theorem windowIff (odd : Odd n) (l : F ∣ n-1) (r : H ∣ n+1) (U : ℕ)
    (bound : n < (1 + F.lcm H * (U+1)) * leastPartner n (F.lcm H)) :
    n.Prime ↔ (∃ a t : ZMod n, Certificate n F H a t) ∧
      ∀ j : ℕ, 0 < j → j ≤ U → 1 + F.lcm H * j < n → n % (1 + F.lcm H * j) ≠ 0 := by
  constructor
  · intro hp
    refine ⟨witnesses hp odd l r,?_⟩
    intro j hj _ lt bad
    have pos := hp.one_lt
    have m := Nat.lcm_pos (Nat.pos_of_dvd_of_pos l (by omega)) (Nat.pos_of_dvd_of_pos r (by omega))
    have prod := Nat.mul_pos m hj
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero bad) with e|e
    · omega
    · exact lt.ne e
  · rintro ⟨⟨a,t,c⟩,scan⟩
    exact certify c U bound scan

/-- If the shared modulus is sufficiently large the window can be empty. -/
theorem wideIff (odd : Odd n) (l : F ∣ n-1) (r : H ∣ n+1)
    (wide : n < 2*(1 + F.lcm H)) :
    n.Prime ↔ ∃ a t : ZMod n, Certificate n F H a t := by
  constructor
  · exact fun hp => witnesses hp odd l r
  rintro ⟨a,t,c⟩
  by_contra no
  obtain ⟨x,y,u,v,e,h,_⟩ := cofactor c no
  have d := (Nat.modEq_iff_dvd' u.le).mp h.symm
  have size := Nat.le_of_dvd (by omega : 0 < x-1) d
  have cut := Nat.mul_le_mul (show 1 + F.lcm H ≤ x by omega) (show 2 ≤ y by omega)
  rw [mul_comm,← e] at cut
  exact (not_le_of_gt wide) cut

/-- Extensional characterization, not a complexity claim. -/
theorem fullIff (odd : Odd n) :
    n.Prime ↔ ∃ a t : ZMod n, Certificate n (n-1) (n+1) a t := by
  apply wideIff odd dvd_rfl dvd_rfl
  by_cases h : 1 < n
  · have m := Nat.lcm_pos (by omega : 0 < n-1) (by omega : 0 < n+1)
    have b := Nat.le_of_dvd m (Nat.dvd_lcm_right (n-1) (n+1))
    omega
  · omega

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow
