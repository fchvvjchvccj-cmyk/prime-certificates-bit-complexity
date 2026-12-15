import RaceTurnOrder

/-! 从旧的 X_j 开始，每次最多推进 D 个 q 次幂。末段截断，不另外计算旧总幂。 -/
namespace BitRace.PlusTrace.Turn.Order
variable {R : Type} [CommRing R] [DecidableEq R] {s D q k : ℕ} {x : R}

def scan (q D : ℕ) (s : ℕ) (x : R) : Option ℕ :=
  if s≤D ∨ D=0 then
    if Strip.binary x (q^s)=1 then some 0 else none
  else
    let w := Strip.binary x (q^D)
    if w=1 then some 0 else (scan q D (s-D) w).map (D+·)
termination_by s
decreasing_by omega

theorem scan_hit : (scan q D s x).isSome=true ↔ x^(q^s)=1 := by
  induction s using Nat.strong_induction_on generalizing x with
  | ind s ih =>
    rw [scan]
    simp only [Strip.binary_eq]
    split
    · split <;> simp_all
    next h =>
      have he : (x^(q^D))^(q^(s-D))=x^(q^s) := by
        rw [←pow_mul,←pow_add,Nat.add_sub_of_le (by omega : D≤ s)]
      split
      next hw => rw [←he,hw,one_pow];simp
      · rw [Option.isSome_map,ih (s-D) (by omega),he]

omit [DecidableEq R] in
theorem advance (x : R) (q : ℕ) {i j : ℕ} (h : i≤j) (ht : x^(q^i)=1) :
    x^(q^j)=1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_mul,ht,one_pow]

theorem located (hd : 0<D) (hs : 0<s) (hx : x≠1) (h : scan q D s x=some k) :
    D ∣ k ∧ k<s ∧ x^(q^k)≠1 ∧ (x^(q^k))^(q^D)=1 := by
  induction s using Nat.strong_induction_on generalizing x k with
  | ind s ih =>
    rw [scan] at h
    simp only [Strip.binary_eq] at h
    split at h
    next he =>
      split at h
      next ht =>
        cases h
        simpa only [pow_zero,pow_one] using
          And.intro (dvd_zero D) ⟨hs,hx,advance x q (by omega : s≤D) ht⟩
      · contradiction
    next he =>
      split at h
      next ht =>
        cases h
        simp only [pow_zero,pow_one]
        exact ⟨dvd_zero _,hs,hx,ht⟩
      next ht =>
        obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hh,hl,hn,hw⟩ := ih (s-D) (by omega) (by omega) ht hi
        rw [pow_add,pow_mul]
        exact ⟨dvd_add (dvd_refl _) hh,by omega,hn,hw⟩

end BitRace.PlusTrace.Turn.Order
