import BitRace.EF.Criterion.Decision

/-! A projected partial order. The list need only cover the factored
part of n−1. Soundness uses neither a discriminant nor the factorization of the cofactor.
All costs of obtaining and checking the list remain with the backend. -/
namespace BitRace.ShortOrder

open EF.Criterion EF.Criterion.LargeOrder

variable {n p a u j f : ℕ} {l : List ℕ}

/-- Sufficient information on the projection exponent and the factored part. -/
def Split (n u : ℕ) (l : List ℕ) :=
  n = u * l.prod + 1 ∧ ∀ q ∈ l, Nat.Prime q

theorem square_sound (hc : Check n f a) (hl : n < f^2) : n.Prime := by
  have ha := hc.1
  have lt := hc.2.1
  have hf : 0 < f := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hl
  by_contra h
  have pd := Nat.minFac_prime (show n ≠ 1 by omega)
  have sq := Nat.minFac_sq_le_self (show 0 < n by omega) h
  have dv := exact_forces hf (check_iff.mp hc) _ pd (Nat.minFac_dvd n) sq
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt pd.one_lt) dv
  exact hl.not_ge ((Nat.pow_le_pow_left (by omega : f ≤ n.minFac) 2).trans sq)

/-- Neither a call to hit nor a division by the final order occurs here. -/
def projected (n a u : ℕ) (l : List ℕ) : Bool :=
  let y := (Binary.compute n a u).1
  if 0 < y ∧ y < n ∧ (Binary.compute n y l.prod).1 = 1 then
    let v := strip n y l 1 1
    decide (n < v.1^2 ∧ n.Coprime v.2)
  else false

theorem partial_strip {y : ℕ} (pr : ∀ q ∈ l, Nat.Prime q)
    (hy : 0 < y) (lt : y < n) (he : y^l.prod % n = 1) :
    let v := strip n y l 1 1
    v.1 ∣ l.prod ∧ Tracks n y v.1 v.1 v.2 := by
  have hn : 1 < n := by omega
  have hi : Tracks n y (1*l.prod) 1 1 := by
    rw [one_mul]
    refine ⟨?_, fun _ => Nat.coprime_one_right _, ?_⟩
    · rw [Nat.ModEq, Nat.mod_eq_of_lt hn, he]
    · intro _ d hd hd'
      exact (hd.ne_one (Nat.dvd_one.mp hd')).elim
  simpa only [one_mul] using strip_spec hn hy pr hi

/-- Sound even if the controller chooses an unrelated exponent and list.
Only primality of list entries matters to this direction. -/
theorem projected_sound (pr : ∀ q ∈ l, Nat.Prime q) (h : projected n a u l = true) :
    n.Prime := by
  simp only [projected, Binary.value] at h
  split at h
  next hy =>
    have track := (partial_strip pr hy.1 hy.2.1 hy.2.2).2
    obtain ⟨big,g⟩ := of_decide_eq_true h
    exact square_sound (tracked hy.1 hy.2.1 track g) big
  next => contradiction

/-- On primes, projection can remove a factor of at most u from the order.
The same good base works simultaneously for every allowed split. -/
theorem projected_complete (hp : p.Prime) (sp : Split p u l)
    (hu : u ≤ 2^j) (ha : 0 < a) (lt : a < p)
    (strong : 2^((p.size+1)/2+j) < orderOf (a : ZMod p)) :
    projected p a u l = true := by
  let y := a^u % p
  have pos : 0 < y := Nat.pos_of_ne_zero fun h =>
    Nat.not_dvd_of_pos_of_lt ha lt (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  have yl : y < p := Nat.mod_lt _ hp.pos
  have eq : u*l.prod = p-1 := by have := sp.1; omega
  have ep : y^l.prod % p = 1 := by
    have h := Nat.ModEq.pow_totient
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha lt)).symm
    rw [Nat.totient_prime hp, Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h
    have hv := (Nat.mod_modEq (a^u) p).pow l.prod
    rw [← pow_mul, eq, Nat.ModEq] at hv
    exact hv.trans h
  obtain ⟨dv,t⟩ := partial_strip sp.2 pos yl ep
  let f := (strip p y l 1 1).1
  have fp : 0 < f := by
    have lp : 0 < l.prod := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at eq
      have := hp.two_le
      omega
    exact Nat.pos_of_dvd_of_pos dv lp
  have up : 0 < u := by
    have := hp.two_le
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at eq
    omega
  have div : orderOf (a : ZMod p) ∣ u*f := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul]
    have he : (y : ZMod p) = (a : ZMod p)^u := by
      rw [show y = a^u%p from rfl, ZMod.natCast_mod, Nat.cast_pow]
    rw [← he]
    exact power_one_iff.mpr t.unit
  have big : 2^((p.size+1)/2) < f := by
    by_contra! h
    rw [pow_add, mul_comm] at strong
    exact strong.not_ge ((Nat.le_of_dvd (Nat.mul_pos up fp) div).trans (Nat.mul_le_mul hu h))
  have size : p < f^2 := by
    refine (Nat.lt_size_self _).trans_le (le_trans ?_ (Nat.pow_le_pow_left big.le 2))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simp only [projected, Binary.value]
  rw [ite_eq_left (show 0 < y ∧ y < p ∧ y^l.prod % p = 1 from ⟨pos,yl,ep⟩)]
  exact decide_eq_true ⟨size,t.paid hp⟩

end BitRace.ShortOrder
