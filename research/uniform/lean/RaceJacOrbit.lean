import RaceSextRows

/-! 三幂主单位的精确周期、几何坐标传播和重因子消去。 -/
namespace BitRace.Jac

theorem period {g : ℕ} (big : 1<g) (first : 3 ∣ g-1) (next : ¬9 ∣ g-1)
    (k i : ℕ) : 1 ≡ g^i [MOD 3^(k+1)] ↔ 3^k ∣ i := by
  by_cases e : i=0
  · simp [e,Nat.ModEq]
  have u : ¬3 ∣ g := by omega
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := Nat.multiplicity_pow_sub_pow (p:=3) (by decide) big first u e
  rw [one_pow,multiplicity_eq_of_dvd_of_not_dvd (k:=1) (show 3^1 ∣ g-1 by simpa using first) next] at h
  have lt : 1<g^i := one_lt_pow₀ big e
  have f : FiniteMultiplicity 3 (g^i-1) := Nat.finiteMultiplicity_iff.mpr ⟨by decide,by omega⟩
  have f' : FiniteMultiplicity 3 i := Nat.finiteMultiplicity_iff.mpr ⟨by decide,by omega⟩
  rw [Nat.modEq_iff_dvd' lt.le,f.pow_dvd_iff_le_multiplicity,h,f'.pow_dvd_iff_le_multiplicity]
  omega

theorem separate {g : ℕ} (big : 1<g) (first : 3 ∣ g-1) (next : ¬9 ∣ g-1)
    (k : ℕ) {i j : ℕ} (le : i≤j) (short : j<3^k)
    (same : g^i ≡ g^j [MOD 3^(k+1)]) : i=j := by
  have cp : Nat.Coprime 3 g := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega)
  have h : 1 ≡ g^(j-i) [MOD 3^(k+1)] := by
    apply Nat.ModEq.cancel_left_of_coprime ((cp.pow_left (k+1)).pow_right i)
    rwa [mul_one,←pow_add,Nat.add_sub_of_le le]
  have d := (period big first next k _).mp h
  by_contra ne
  have := Nat.le_of_dvd (show 0<j-i by omega) d
  omega

variable {S : Type*} [CommRing S]

theorem liftPow (z : S) (t q n : ℕ) (dq : q ∣ n) :
    (q:S)^(t+2) ∣ (1+(q:S)^(t+1)*z)^n-1 := by
  let w : S := (q:S)^(t+1)*z
  have aux (i : ℕ) : (q:S)^(t+2) ∣ (1+w)^i-1-i*w := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨a*(1+w)+i*((q:S)^t*z^2),?_⟩
      have hw : w^2=(q:S)^(t+2)*((q:S)^t*z^2) := by
        unfold w
        rw [mul_pow,←pow_mul,show (t+1)*2=t+2+t by omega,pow_add]
        ring
      rw [pow_succ,Nat.cast_succ]
      linear_combination (1+w)*ha + (i:S)*hw
  obtain ⟨a,ha⟩ := aux n
  obtain ⟨r,hr⟩ := dq
  refine ⟨a+r*z,?_⟩
  change (1+w)^n-1=_
  rw [←sub_add_cancel ((1+w)^n-1) ((n:S)*w),ha,hr,Nat.cast_mul]
  unfold w
  rw [pow_succ (q:S) (t+1)]
  ring

theorem principal (σ : S ≃+* S) (z : S) (q n : ℕ)
    (dq : q ∣ n) (top : z^n=σ z) (one : (q:S) ∣ z-1)
    (v : ℕ) : (q:S)^(v+1) ∣ z-1 := by
  induction v with
  | zero => simpa
  | succ t ih =>
    obtain ⟨u,hu⟩ := ih
    have h := liftPow u t q n dq
    rw [←hu,add_sub_cancel,top] at h
    obtain ⟨a,ha⟩ := h
    refine ⟨σ.symm a,σ.injective ?_⟩
    simpa using ha

theorem propagate {I K : Type*} [Field K] (r : I) (s c : I → I)
    (n : ℕ) (f g : I → K)
    (cover : ∀ i, ∃ j : ℕ, i=s^[j] r ∨ i=c (s^[j] r))
    (fs : ∀ i, f (s i)=f i^n) (gs : ∀ i, g (s i)=g i^n)
    (fc : ∀ i, f (c i)=(f i)⁻¹) (gc : ∀ i, g (c i)=(g i)⁻¹)
    (same : f r=g r) : f=g := by
  have h (j : ℕ) : f (s^[j] r)=g (s^[j] r) := by
    induction j with
    | zero => exact same
    | succ t ih => rw [Function.iterate_succ_apply',fs,gs,ih]
  funext i
  obtain ⟨j,e|e⟩ := cover i
  · rw [e,h]
  rw [e,fc,gc,h]

#print axioms period
#print axioms separate
#print axioms principal
#print axioms propagate
end BitRace.Jac
