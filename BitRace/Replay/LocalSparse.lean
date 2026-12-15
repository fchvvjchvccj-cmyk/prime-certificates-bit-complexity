import BitRace.Replay.LocalIsolate

/-! Short sparse polynomials which vanish at every primitive root
but jointly exclude all smaller orders in characteristic zero. -/
namespace BitRace.LocalNorm.Short
open Finset Polynomial
variable {h l d : ℕ} {K : Type} [Field K] {z : K}

noncomputable def row (h l : ℕ) : ℤ[X] :=
  ∑ i ∈ range l, X^((h/l)*i)

noncomputable def screen (h : ℕ) : ℤ[X] :=
  ∑ l ∈ h.primeFactors, row h l

theorem row_value (hl : l ∈ h.primeFactors) (dh : d ∣ h)
    (root : IsPrimitiveRoot z d) :
    (reduce K (row h l)).eval z = if d ∣ h/l then (l:K) else 0 := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hl
  have e : (reduce K (row h l)).eval z = ∑ i ∈ range l, (z^(h/l))^i := by
    simp only [reduce,row,Polynomial.map_sum,Polynomial.map_pow,map_X,eval_finsetSum,eval_pow,
      eval_X,pow_mul]
  rw [e]
  split
  next good =>
    rw [(root.pow_eq_one_iff_dvd _).mpr good]
    simp
  next bad =>
    have nz : z^(h/l)-1 ≠ 0 := sub_ne_zero.mpr (mt (root.pow_eq_one_iff_dvd _).mp bad)
    apply mul_right_cancel₀ nz
    rw [geom_sum_mul,← pow_mul,Nat.div_mul_cancel dv,(root.pow_eq_one_iff_dvd _).mpr dh,
      sub_self,zero_mul]

theorem live_zero (hp : 0 < h) (root : IsPrimitiveRoot z h) :
    (reduce K (screen h)).eval z = 0 := by
  rw [reduce,screen,Polynomial.map_sum,eval_finsetSum]
  apply sum_eq_zero
  intro l hl
  change (reduce K (row h l)).eval z = 0
  rw [row_value hl (dvd_refl h) root]
  have pr := Nat.prime_of_mem_primeFactors hl
  have dv := (Nat.mem_primeFactors.mp hl).2.1
  exact ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hp dv) pr.pos)
    (Nat.div_lt_self hp pr.one_lt))

theorem proper_prime (mem : d ∈ h.properDivisors) :
    ∃ l ∈ h.primeFactors, d ∣ h/l := by
  obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp mem
  have pos := Nat.pos_of_mem_properDivisors mem
  have hpos : 0 < h := by omega
  have mul := Nat.div_mul_cancel dvd
  have low : 1 < h/d := by
    by_contra! no
    have := Nat.mul_le_mul_right d no
    omega
  obtain ⟨l,pr,x⟩ := Nat.exists_prime_and_dvd (by omega : h/d ≠ 1)
  have a := dvd_trans (mul_dvd_mul_right x d) (dvd_of_eq mul)
  have b : l ∣ h := dvd_trans (dvd_mul_right _ _) a
  exact ⟨l,Nat.mem_primeFactors.mpr ⟨pr,b,hpos.ne'⟩, (Nat.dvd_div_iff_mul_dvd b).mpr a⟩

theorem proper_nonzero (mem : d ∈ h.properDivisors) {x : ℂ}
    (root : IsPrimitiveRoot x d) : (reduce ℂ (screen h)).eval x ≠ 0 := by
  obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp mem
  let a (l : ℕ) := if d ∣ h/l then l else 0
  have eq : (reduce ℂ (screen h)).eval x = ((∑ l ∈ h.primeFactors, a l:ℕ):ℂ) := by
    rw [reduce,screen,Polynomial.map_sum,eval_finsetSum,Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    change (reduce ℂ (row h i)).eval x = _
    rw [row_value hi dvd root]
    simp only [a,apply_ite Nat.cast,Nat.cast_zero]
  obtain ⟨l,ml,small⟩ := proper_prime mem
  have good : 0 < ∑ i ∈ h.primeFactors, a i :=
    lt_of_lt_of_le (by simpa [a,small] using (Nat.prime_of_mem_primeFactors ml).pos : 0 < a l)
      (single_le_sum (fun _ _ => Nat.zero_le _) ml)
  rw [eq]
  exact_mod_cast good.ne'

end BitRace.LocalNorm.Short


/-! The total mass of the sparse vanishing polynomial is at most
the order, irrespective of cyclotomic coefficient growth. -/
namespace BitRace.LocalNorm.Short
open Polynomial Finset
variable {h : ℕ}

theorem sum_prod (S : Finset ℕ) (prime : ∀ i ∈ S, 2 ≤ i) :
    ∑ i ∈ S, i ≤ ∏ i ∈ S, i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s fresh ih =>
    have ha := prime a (mem_insert_self _ _)
    have low (i) (hi : i ∈ s) := prime i (mem_insert_of_mem hi)
    rw [sum_insert fresh,prod_insert fresh]
    rcases eq_empty_or_nonempty s with eq|ne
    · simp [eq]
    obtain ⟨i,hi⟩ := ne
    have le : 2 ≤ ∑ i ∈ s, i := (low _ hi).trans (single_le_sum (fun j _ => Nat.zero_le j) hi)
    have top := ih low
    nlinarith

theorem cost (hp : 0 < h) : mass (screen h) ≤ h := by
  have a : ∑ j ∈ h.primeFactors, j ≤ h :=
    (sum_prod _ (fun j hj => (Nat.prime_of_mem_primeFactors hj).two_le)).trans
      (Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd _))
  have each (j : ℕ) (s : Finset ℕ) : (∑ i ∈ s, ((row h j).coeff i).natAbs) ≤ j := by
    calc
      _ ≤ ∑ i ∈ s, ∑ t ∈ range j, (((X:ℤ[X])^((h/j)*t)).coeff i).natAbs := by
        apply sum_le_sum
        intro i _
        rw [row,finsetSum_coeff]
        exact Int.natAbs_sum_le _ _
      _ = ∑ t ∈ range j, ∑ i ∈ s, (((X:ℤ[X])^((h/j)*t)).coeff i).natAbs := sum_comm
      _ ≤ ∑ _t ∈ range j, 1 := by
        apply sum_le_sum
        intro t _
        simp only [coeff_X_pow,apply_ite Int.natAbs,Int.natAbs_one,Int.natAbs_zero,sum_ite_eq']
        split <;> omega
      _ = j := by simp
  unfold mass
  let s := range ((screen h).natDegree+1)
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ h.primeFactors, ((row h j).coeff i).natAbs := by
      apply sum_le_sum
      intro i _
      rw [screen,finsetSum_coeff]
      exact Int.natAbs_sum_le _ _
    _ = ∑ j ∈ h.primeFactors, ∑ i ∈ s, ((row h j).coeff i).natAbs := sum_comm
    _ ≤ _ := (sum_le_sum fun j _ => each j s).trans a

theorem screen_degree (hp : 0 < h) : (screen h).natDegree < h := by
  refine lt_of_le_of_lt ?_ (show h-1 < h by omega)
  apply natDegree_sum_le_of_forall_le
  intro l hl
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [natDegree_X_pow]
  have pr := Nat.prime_of_mem_primeFactors hl
  have dv := (Nat.mem_primeFactors.mp hl).2.1
  have lt := Nat.mul_lt_mul_of_pos_left (mem_range.mp hi)
    (Nat.div_pos (Nat.le_of_dvd hp dv) pr.pos)
  rw [Nat.div_mul_cancel dv] at lt
  omega

noncomputable def wrap (h : ℕ) : ℤ[X] := X^h-C 1

theorem wrap_degree (h : ℕ) : (wrap h).natDegree = h := natDegree_X_pow_sub_C _

theorem wrap_mass (h : ℕ) : mass (wrap h) ≤ 2 := by
  unfold mass
  let s := range ((wrap h).natDegree+1)
  have each (j : ℕ) : (∑ i ∈ s, (((X:ℤ[X])^j).coeff i).natAbs) ≤ 1 := by
    simp only [coeff_X_pow,apply_ite Int.natAbs,Int.natAbs_one,Int.natAbs_zero,sum_ite_eq']
    split <;> omega
  have e := Nat.add_le_add (each h) (each 0)
  rw [← sum_add_distrib] at e
  refine le_trans ?_ e
  apply sum_le_sum
  intro i _
  rw [wrap,coeff_sub,map_one,pow_zero]
  exact Int.natAbs_sub_le _ _

end BitRace.LocalNorm.Short
