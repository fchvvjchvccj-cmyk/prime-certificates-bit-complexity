import BitRace.Replay.Composite.JointPath
import BitRace.EF.Criterion.Decision

/-! 交叉核验 E0a 的实际剥除。这里完全不要求 n 是素数。 -/
namespace BitRace.Replay.Composite.ShortWord

open BitRace.EF.Criterion BitRace.EF.Criterion.LargeOrder

variable {n a m F q D : ℕ} {l : List ℕ}

theorem keeps_divisor (hq : q.Prime) (hf : 0 < F) (hd : F ∣ D)
    (hh : D ∣ F*(q*m)) (hn : ¬ D ∣ F*m) : F*q ∣ D := by
  obtain ⟨r,rfl⟩ := hd
  have ht := Nat.dvd_of_mul_dvd_mul_left hf hh
  by_cases h : q ∣ r
  · exact Nat.mul_dvd_mul_left _ h
  · have hc := (hq.coprime_iff_not_dvd.mpr h).symm
    exact (hn (Nat.mul_dvd_mul_left _ (hc.dvd_of_dvd_mul_left ht))).elim

theorem exact_strip (hn : 1 < n) (hl : ∀ p ∈ l, Nat.Prime p)
    (hf : 0 < F) (hd : F ∣ orderOf (a : ZMod n))
    (hu : orderOf (a : ZMod n) ∣ F*l.prod) (c : ℕ) :
    (strip n a l F c).1 = orderOf (a : ZMod n) := by
  induction l generalizing F c with
  | nil =>
    rw [List.prod_nil,mul_one] at hu
    exact Nat.dvd_antisymm hd hu
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    have hr := fun d h => hl d (List.mem_cons_of_mem p h)
    have he : a^(F*l.prod)%n = 1 ↔ orderOf (a : ZMod n) ∣ F*l.prod := by
      rw [orderOf_dvd_iff_pow_eq_one,power_one_iff,Nat.ModEq,Nat.mod_eq_of_lt hn]
    rw [List.prod_cons] at hu
    simp only [strip,Binary.value]
    split
    next h => exact ih hr hf hd (he.mp h) _
    next h =>
      exact ih hr (Nat.mul_pos hf hp.pos) (keeps_divisor hp hf hd hu (mt he.mpr h))
        (by rw [mul_assoc]; exact hu) _

theorem stripped_order (hl : Certified n l) (hn : 1 < n) (hu : a^(n-1)%n = 1) :
    (strip n a l 1 1).1 = orderOf (a : ZMod n) := by
  apply exact_strip hn hl.2 (by decide) (one_dvd _)
  rw [one_mul,hl.1,orderOf_dvd_iff_pow_eq_one,power_one_iff,Nat.ModEq,Nat.mod_eq_of_lt hn]
  exact hu

/-- 在主幂通过的分支，先测立方门槛可以跳过末端 gcd。
    已做过的指数剥除与累乘仍然需要计费。 -/
theorem fails_gate (hl : Certified n l) (hn : 1 < n) (hu : a^(n-1)%n = 1)
    (ht : orderOf (a : ZMod n)^3 ≤ n) :
    (strip n a l 1 1).1^3 ≤ n ∧ attempt n a l = false := by
  rw [stripped_order hl hn hu]
  refine ⟨ht,?_⟩
  unfold attempt
  split
  · simp [stripped_order hl hn hu,ht.not_gt]
  · rfl

theorem cube_strip [NeZero m] (h : Cube m n a) (hl : Certified n l) :
    (strip n a l 1 1).1 = 3 ∧ attempt n a l = false := by
  have ha := h.large
  have he := h.eq
  have hn : 27 ≤ n := by nlinarith [Nat.pow_le_pow_left ha 3]
  obtain ⟨_,_,_,_,_,_,_,_,_,hu,_⟩ := h.facts
  exact ⟨(stripped_order hl (by omega) hu).trans h.order,
    (fails_gate hl (by omega) hu (by rw [h.order]; exact hn)).2⟩

theorem actual (m b : ℕ) [NeZero m] :
    ∃ n a i : ℕ, b < n.size ∧ n%2 = 1 ∧ ¬ n.Prime ∧
      Dyadic.blocked (Dyadic.guard m) n = false ∧ Dyadic.hit n = false ∧
      (∀ K, Dyadic.work K n = Dyadic.longest K n.size) ∧
      i < 2^width n.size ∧ a = 1+i ∧ (Binary.compute n a (n-1)).1 = 1 ∧
      n.size ≤ (Binary.compute n a (n-1)).2 + 2 ∧ 12^3 ≤ n ∧
      ∀ l, Certified n l → (strip n a l 1 1).1 = 12 ∧ attempt n a l = false := by
  obtain ⟨a,n,hl,_,_,ho,hp,hb,hh,hc,⟨i,hi,ha⟩,hu,hr,hn⟩ := together m b
  have hn' : 1 < n := by omega
  refine ⟨n,a,i,hl,ho,hp,hb,hh,hc,hi,ha,by rw [Binary.value,hu],?_,hn,fun l h => ?_⟩
  · have := Binary.pred_size hn'
    have := (Binary.spec n a (n-1)).2.1
    rw [Binary.count]
    omega
  · exact ⟨(stripped_order h hn' hu).trans hr,
      (fails_gate h hn' hu (by rw [hr]; exact hn)).2⟩

#print axioms stripped_order
#print axioms cube_strip
#print axioms actual

end BitRace.Replay.Composite.ShortWord
