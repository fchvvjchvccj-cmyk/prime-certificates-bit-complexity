import BitRace.Replay.LocalCoefficients

/-! Coefficient mass of signed integer polynomials. -/
namespace BitRace.LocalNorm.Halve
open Polynomial Finset Short
variable {ι : Type} {f g : ℤ[X]}

theorem portion (s : Finset ℕ) (f : ℤ[X]) : (∑ i ∈ s, (f.coeff i).natAbs) ≤ mass f := by
  let t := range (f.natDegree+1)
  have e : ∑ i ∈ s ∩ t, (f.coeff i).natAbs = ∑ i ∈ s, (f.coeff i).natAbs := by
    refine sum_subset inter_subset_left ?_
    intro i hi no
    have large : f.natDegree < i := by
      by_contra! le
      exact no (mem_inter.mpr ⟨hi,mem_range.mpr (by omega)⟩)
    rw [coeff_eq_zero_of_natDegree_lt large,Int.natAbs_zero]
  rw [← e]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => Nat.zero_le _)

theorem many (s : Finset ι) (p : ι → ℤ[X]) :
    mass (∑ i ∈ s, p i) ≤ ∑ i ∈ s, mass (p i) := by
  let u := range ((∑ i ∈ s, p i).natDegree+1)
  calc
    _ ≤ ∑ j ∈ u, ∑ i ∈ s, ((p i).coeff j).natAbs := by
      apply sum_le_sum
      intro i _
      rw [finsetSum_coeff]
      exact Int.natAbs_sum_le _ _
    _ = ∑ i ∈ s, ∑ j ∈ u, ((p i).coeff j).natAbs := sum_comm
    _ ≤ _ := sum_le_sum fun _ _ => portion _ _

theorem plus (f g : ℤ[X]) : mass (f+g) ≤ mass f+mass g := by
  let u := range ((f+g).natDegree+1)
  have h := Nat.add_le_add (portion u f) (portion u g)
  rw [← sum_add_distrib] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro i _
  rw [coeff_add]
  exact Int.natAbs_add_le _ _

theorem negative (f : ℤ[X]) : mass (-f) ≤ mass f := by
  apply le_trans _ (portion (range ((-f).natDegree+1)) f)
  apply sum_le_sum
  intro i _
  simp

theorem minus (f g : ℤ[X]) : mass (f-g) ≤ mass f+mass g := by
  rw [sub_eq_add_neg]
  exact (plus _ _).trans (Nat.add_le_add_left (negative g) _)

theorem term (c : ℤ) (i : ℕ) : mass (C c * X^i) ≤ c.natAbs := by
  unfold mass
  simp only [coeff_C_mul_X_pow,apply_ite Int.natAbs,Int.natAbs_zero,sum_ite_eq']
  split <;> omega

theorem scaled (c : ℤ) (f : ℤ[X]) : mass (C c*f) ≤ c.natAbs * mass f := by
  simp only [mass,coeff_C_mul,Int.natAbs_mul,← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (portion _ f)

theorem shifted (f : ℤ[X]) (j : ℕ) : mass (f*X^j) ≤ mass f := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow,Finset.sum_mul]
  refine (many _ _).trans ?_
  apply sum_le_sum
  intro i _
  rw [mul_assoc,← pow_add]
  exact term _ _

theorem multiplied (f g : ℤ[X]) : mass (f*g) ≤ mass f*mass g := by
  conv_lhs => rw [g.as_sum_range_C_mul_X_pow,Finset.mul_sum]
  conv_rhs => rhs;rw [mass]
  rw [Finset.mul_sum]
  refine (many _ _).trans ?_
  apply sum_le_sum
  intro i _
  rw [← mul_assoc,mul_comm f,mul_comm (mass f)]
  exact (shifted _ _).trans (scaled _ _)

theorem partition (f : ℤ[X]) : mass (ev f) + mass (od f) ≤ mass f := by
  let a := (range ((ev f).natDegree+1)).image fun i => i*2
  let b := (range ((od f).natDegree+1)).image fun i => i*2+1
  have apart : Disjoint a b := by
    apply disjoint_left.mpr
    rintro _ h g
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,e⟩ := mem_image.mp g
    omega
  have cut := portion (a ∪ b) f
  rw [sum_union apart] at cut
  unfold a b at cut
  rw [sum_image (by intro i _ j _ eq;dsimp only at eq;omega),sum_image (by intro i _ j _ eq;dsimp only at eq;omega)] at cut
  simpa only [mass,ev,od,coeff_contract (by decide : 2 ≠ 0),coeff_divX] using cut

end BitRace.LocalNorm.Halve


/-! Reduction cannot increase coefficient mass. A joint pair can
therefore at most square its total mass in a single round. -/
namespace BitRace.LocalNorm.Halve
open Polynomial Finset Short

theorem term_mod (k : ℕ) (a : ℤ) (i : ℕ) :
    mass ((C a*X^i)%ₘ cyclotomic (order k) ℤ) ≤ a.natAbs := by
  let m := cyclotomic (order k) ℤ
  have hm : m.Monic := cyclotomic.monic _ _
  have d : m.natDegree = 2^k := by
    rw [show m = _ from cyclo ℤ k,← map_one (C : ℤ →+* ℤ[X]),natDegree_X_pow_add_C]
  have hn : 0 < 2^k := by positivity
  change mass ((C a*X^i)%ₘ m) ≤ _
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases small : i < 2^k
    · have deg : (C a*X^i).natDegree < m.natDegree :=
        (natDegree_C_mul_X_pow_le _ _).trans_lt (small.trans_eq d.symm)
      rw [(modByMonic_eq_self_iff hm).mpr (degree_lt_degree deg)]
      exact term _ _
    · have div : m ∣ C a*X^i - -(C a*X^(i-2^k)) := by
        refine ⟨C a*X^(i-2^k),?_⟩
        rw [show m = _ from cyclo ℤ k,sub_neg_eq_add,add_mul,one_mul]
        conv_lhs => lhs;rw [← Nat.add_sub_of_le (le_of_not_gt small)]
        rw [pow_add]
        ring
      rw [modByMonic_eq_of_dvd_sub hm div,neg_modByMonic]
      exact (negative _).trans (ih (i-2^k) (by omega))

theorem modulo (k : ℕ) (f : ℤ[X]) :
    mass (f%ₘ cyclotomic (order k) ℤ) ≤ mass f := by
  conv_lhs => rw [← modByMonicHom_apply,f.as_sum_range_C_mul_X_pow,_root_.map_sum]
  refine (many _ _).trans ?_
  apply sum_le_sum
  intro i _
  exact term_mod k _ _

noncomputable def weight (w : Pair) := mass w.u + mass w.v

theorem reduce_bound (k : ℕ) (w : Pair) : weight (rest k w) ≤ weight w :=
  Nat.add_le_add (modulo _ _) (modulo _ _)

theorem times_X (f : ℤ[X]) : mass (X*f) ≤ mass f := by
  rw [mul_comm]
  simpa using shifted f 1

theorem sq_size (f : ℤ[X]) : mass (f^2) ≤ mass f ^ 2 := by
  simpa only [pow_two] using multiplied f f

theorem first_bound (f : ℤ[X]) :
    mass (ev f^2-X*od f^2) ≤ mass f ^ 2 := by
  refine (minus _ _).trans ((Nat.add_le_add (sq_size _)
    ((times_X _).trans (sq_size _))).trans ?_)
  have e := Nat.pow_le_pow_left (partition f) 2
  nlinarith [Nat.zero_le (mass (ev f)*mass (od f))]

theorem mixed (f g : ℤ[X]) :
    mass (ev f*ev g-X*(od f*od g)) ≤ mass f*mass g := by
  refine (minus _ _).trans ((Nat.add_le_add (multiplied _ _)
    ((times_X _).trans (multiplied _ _))).trans ?_)
  have e := Nat.mul_le_mul (partition f) (partition g)
  nlinarith

theorem step_bound (k : ℕ) (w : Pair) :
    weight (step k w) ≤ weight w ^ 2 := by
  let t := ev w.u*ev w.v - X*(od w.u*od w.v)
  have twice : mass ((1+1)*t) ≤ 2*(mass w.u*mass w.v) := by
    rw [add_mul,one_mul,two_mul]
    exact (plus _ _).trans (Nat.add_le_add (mixed _ _) (mixed _ _))
  apply le_trans (reduce_bound k (shrink w))
  apply le_trans (Nat.add_le_add (first_bound w.u) twice)
  unfold weight
  nlinarith

end BitRace.LocalNorm.Halve


/-! At each stage the number of slots halves. The magnitude bit
budget for each slot doubles, so the product does not grow. -/
namespace BitRace.LocalNorm.Halve
open Polynomial Finset Short
variable {k i b : ℕ} {w : Pair}

def Fits (k b : ℕ) (w : Pair) :=
  w.u.natDegree < 2^k ∧ w.v.natDegree < 2^k ∧ weight w < 2^b

theorem entry (k : ℕ) (f : ℤ[X]) : Fits k (mass f+1).size (init k f) := by
  have live : mass (1 : ℤ[X]) = 1 := by simp [mass]
  refine ⟨(capacity k _).1,(capacity k _).2,?_⟩
  have cost := reduce_bound k (⟨-f,1⟩ : Pair)
  refine lt_of_le_of_lt cost (lt_of_le_of_lt ?_ (Nat.lt_size_self _))
  exact Nat.add_le_add (negative f) live.le

theorem Fits.next (h : Fits (k+1) b w) : Fits k (2*b) (step k w) := by
  refine ⟨(capacity k _).1,(capacity k _).2,?_⟩
  rw [mul_comm 2 b,pow_mul]
  exact (step_bound _ _).trans_lt (Nat.pow_lt_pow_left h.2.2 (by decide))

theorem one_slot (i : ℕ) (f : ℤ[X]) : (f.coeff i).natAbs ≤ mass f := by
  simpa using portion {i} f

theorem Fits.each (h : Fits k b w) (i : ℕ) :
    (w.u.coeff i).natAbs.size ≤ b ∧ (w.v.coeff i).natAbs.size ≤ b := by
  have up := h.2.2
  unfold weight at up
  have a := one_slot i w.u
  have c := one_slot i w.v
  exact ⟨Nat.size_le.mpr (by omega),Nat.size_le.mpr (by omega)⟩

noncomputable def stage (k : ℕ) (w : Pair) : ℕ → Pair
  | 0 => w
  | j+1 => step (k-(j+1)) (stage k w j)

theorem Fits.stage_bound (h : Fits k b w) (le : i ≤ k) :
    Fits (k-i) (2^i*b) (stage k w i) := by
  induction i with
  | zero => simpa [stage] using h
  | succ i ih =>
    have p := ih (by omega)
    rw [show k-i = k-(i+1)+1 by omega] at p
    rw [stage,pow_succ',mul_assoc]
    exact p.next

def payload (k b i : ℕ) := 2*2^(k-i)*(2^i*b+1)

theorem bits_at (le : i ≤ k) (b : ℕ) : payload k b i ≤ 2*2^k*(b+1) := by
  have bound := Nat.pow_le_pow_right (show (0:ℕ)<2 by decide) (Nat.sub_le k i)
  have eq : 2^(k-i)*2^i = (2:ℕ)^k := by rw [← pow_add,Nat.sub_add_cancel le]
  calc
    _ = 2*(2^(k-i)*2^i)*b + 2*2^(k-i) := by unfold payload;ring
    _ ≤ _ := by rw [eq];nlinarith

theorem total_bits (k b : ℕ) :
    ∑ i ∈ range (k+1), payload k b i ≤ (k+1)*(2*2^k*(b+1)) := by
  exact (sum_le_card_nsmul _ _ _ (fun i hi =>
    bits_at (Nat.le_of_lt_succ (mem_range.mp hi)) b)).trans_eq (by rw [card_range,smul_eq_mul])

end BitRace.LocalNorm.Halve
