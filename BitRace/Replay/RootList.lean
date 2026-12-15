import BitRace.Replay.RootAvoid

/-! The lift performs at most three root chains, even though the
initial modulus may have many residues. -/
namespace BitRace.DigitClass.Lifting.Poly3
open Polynomial Finset
variable {f : Poly3} {q : ℕ}

def hits (f : Poly3) (q : ℕ) := (range q).filter (fun i : ℕ => (q:ℤ) ∣ f.atX i)

noncomputable def reduction (f : Poly3) (q : ℕ) : (ZMod q)[X] :=
  C (f.a : ZMod q)*X^3 + C (f.b : ZMod q)*X^2 +
    C (f.c : ZMod q)*X^1 + C (f.d : ZMod q)*X^0

theorem reduction_live (clean : ¬ (q:ℤ) ∣ f.disc) : f.reduction q ≠ 0 := by
  intro eq
  have e := congrArg (fun P : (ZMod q)[X] => P.coeff 0) eq
  have g := congrArg (fun P : (ZMod q)[X] => P.coeff 1) eq
  simp only [reduction,coeff_add,coeff_C_mul_X_pow,coeff_zero] at e g
  norm_num at e g
  refine clean (divides (x := 0) ?_ ?_)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [atX] using e
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [slope] using g

theorem reduction_degree (f : Poly3) (q : ℕ) : (f.reduction q).natDegree ≤ 3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp only [reduction,coeff_add,coeff_C_mul_X_pow]
  split_ifs <;> first | omega | simp_all

theorem short_list (hp : q.Prime) (clean : ¬ (q:ℤ) ∣ f.disc) :
    (f.hits q).card ≤ 3 := by
  let : Fact q.Prime := ⟨hp⟩
  let toZ := fun i : ℕ => (i : ZMod q)
  have inj : Set.InjOn toZ ↑(f.hits q) := by
    intro i hi j hj h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h |>.eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  have sub : (f.hits q).image toZ ⊆ (f.reduction q).roots.toFinset := by
    intro z hz
    obtain ⟨i,m,rfl⟩ := mem_image.mp hz
    have at_zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (mem_filter.mp m).2
    rw [Multiset.mem_toFinset,mem_roots (reduction_live clean)]
    simp only [IsRoot,reduction,eval_add,eval_mul,eval_C,eval_pow,eval_X,toZ]
    unfold atX at at_zero
    push_cast at at_zero
    linear_combination at_zero
  rw [← card_image_of_injOn inj]
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (reduction_degree _ _)))

theorem base_bound (d : ℤ) (small : q.size ≤ bits d) :
    q < max (2^32) (32*d.natAbs.size) := by
  have t := Nat.size_le.mp small
  unfold bits at t
  rcases le_total (d.natAbs.size.size+4) 32 with low|hi
  · rw [max_eq_left low] at t
    exact t.trans_le (le_max_left _ _)
  · rw [max_eq_right hi,pow_add] at t
    have p := Nat.lt_size.mp (show d.natAbs.size.size-1 < d.natAbs.size.size by omega)
    have step : 2^d.natAbs.size.size = 2^(d.natAbs.size.size-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [step] at t
    exact lt_of_lt_of_le (show q < 32*d.natAbs.size by omega) (le_max_right _ _)

end BitRace.DigitClass.Lifting.Poly3


/-! Degenerate cases, plus a finite choice of the modulus and
the number of precision doublings for ordinary polynomials. -/
namespace BitRace.DigitClass.Lifting.Poly3
variable {f : Poly3} {n F b y : ℕ} {u v : ℤ}

def sole (u v : ℤ) := ((-v)/u).toNat

theorem single_root (ne : u ≠ 0) (h : u*y+v = 0) : sole u v = y := by
  have e : -v = u*(y:ℤ) := by omega
  rw [sole,e,Int.mul_ediv_cancel_left _ ne,Int.toNat_natCast]

def Flat (f : Poly3) (n F b : ℕ) : Prop :=
  if f.alpha = 0 then f.Try n F b (sole (3*f.a) f.b)
  else f.Try n F b (sole (2*f.alpha) f.beta) ∧
    f.Try n F b (sole (f.a*f.alpha) (f.b*f.alpha-f.a*f.beta))

theorem Flat.test (h : Flat f n F b) (reg : f.Regular) (bad : f.disc = 0) (y : ℕ) :
    f.Try n F b y := by
  intro pos low fit root
  have nz (zero : f.a = 0) : f.b ≠ 0 := reg.resolve_left (not_not.mpr zero)
  unfold Flat at h
  split at h
  next zero =>
    have live : f.a ≠ 0 := by
      intro a
      have e := nz a
      simp [alpha,a,e] at zero
    rw [single_root (by exact mul_ne_zero (by decide) live) (triple bad root zero)] at h
    exact h pos low fit root
  next nz' =>
    obtain ⟨l,r⟩ := h
    rcases repeated bad root with left|right
    · rw [single_root (mul_ne_zero (by decide) nz') left] at l
      exact l pos low fit root
    · have live : f.a ≠ 0 := by
        intro a
        have e := nz a
        rw [a] at right
        simp [nz',e] at right
      rw [single_root (mul_ne_zero live nz') right] at r
      exact r pos low fit root

def Accept (f : Poly3) (n F b : ℕ) :=
  (f.disc = 0 ∧ f.Flat n F b) ∨
  ∃ q t : ℕ, q.size ≤ bits f.disc ∧ t ≤ b.size.size ∧ (f.hits q).card ≤ 3 ∧ f.Sift n F b q t

theorem Accept.test (ok : Accept f n F b) (reg : f.Regular) (y : ℕ) : f.Try n F b y := by
  rcases ok with ⟨zero,h⟩|⟨_,_,_,_,_,h⟩
  · exact h.test reg zero y
  · exact h.test y

theorem prime (hp : n.Prime) (fp : 0 < F) (f : Poly3) (b : ℕ) : f.Accept n F b := by
  by_cases eq : f.disc = 0
  · refine Or.inl ⟨eq,?_⟩
    unfold Flat
    split
    · exact clear_prime hp fp _ _ _
    · exact ⟨clear_prime hp fp _ _ _,clear_prime hp fp _ _ _⟩
  obtain ⟨q,pr,size,nd⟩ := prime_modulus eq
  refine Or.inr ⟨q,b.size.size,size.le,le_rfl,short_list pr nd,pr.two_le,enough pr.two_le b,?_⟩
  intro r _ hit
  obtain ⟨z,hz,pass⟩ := inverse pr nd r hit
  exact ⟨z,hz,pass,clear_prime hp fp _ _ _⟩

end BitRace.DigitClass.Lifting.Poly3
