import SqRec
namespace BitRace.Sq
variable {k i d m : ℕ}

theorem off (hk : 3≤k) (di : ¬3 ∣ i) :
    (k+1 ∣ U k i+1 ∨ U k i ≡ 1 [MOD k+1]) ∧ k+1 ∣ V k i+1 := by
  have a := per (su hk) i
  have b := per (sv hk) i
  have y : U k 2=k := by simp [U,L]
  have z : V k 2+2=k*k := (sv hk).rule 0
  have w : k+1 ∣ V k 2+1 := ⟨k-1,by nlinarith [Nat.sub_add_cancel (by omega : 1≤k)]⟩
  rcases (show i%3=1 ∨ i%3=2 by omega) with h|h
  · rw [h] at a b
    exact ⟨.inr a,(Nat.modEq_zero_iff_dvd).mp ((b.add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))⟩
  rw [h,y] at a
  rw [h] at b
  exact ⟨.inl (Nat.modEq_zero_iff_dvd.mp ((a.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))),
    Nat.modEq_zero_iff_dvd.mp ((b.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr w))⟩

theorem onV (hk : 3≤k) (di : 3 ∣ i) : V k i ≡ 2 [MOD k+1] := by
  have b := per (sv hk) i
  rw [Nat.mod_eq_zero_of_dvd di] at b
  exact b

theorem zeroK {f : ℕ → ℕ} (h : Seq k f) (dk : d ∣ k) (i : ℕ) :
    d ∣ f (i+2)+f i := by rw [h.rule];exact dvd_mul_of_dvd_left dk _

theorem oddK {f : ℕ → ℕ} (h : Seq k f) (dk : d ∣ k) (hi : ¬2 ∣ i) :
    d ∣ f i ↔ d ∣ f 1 := by
  obtain ⟨a,rfl⟩ : ∃ a, i=2*a+1 := ⟨i/2,by omega⟩
  clear hi
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 2*(a+1)+1=2*a+1+2 by omega,←ih]
    have r := zeroK h dk (2*a+1)
    exact ⟨fun p => (Nat.dvd_add_right p).mp r,fun p => (Nat.dvd_add_left p).mp r⟩

theorem oddNeg (hk : 3≤k) (hj : 1 < i) (hi : ¬2 ∣ i) :
    ∃ a, ¬3 ∣ a ∧ V k a ∣ U k i+1 := by
  obtain ⟨e,u,no,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : i-1≠0) 2 (by decide)
  cases e with
  | zero => simp at eq;omega
  | succ e =>
    let a := 2^e
    have v : ¬3 ∣ a := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    rw [pow_succ',mul_assoc] at eq
    obtain ⟨l,rfl⟩ : ∃ l, u=2*l+1 := ⟨u/2,by omega⟩
    refine ⟨a,v,?_⟩
    rw [show i=1+2*a*(2*l+1) by unfold a;rw [mul_assoc 2];omega]
    clear eq no hi hj
    induction l with
    | zero =>
      simpa only [mul_zero,zero_add,mul_one,show U k 1=1 from rfl] using (show V k a ∣ U k (1+2*a)+U k 1 by rw [shift hk (su hk)];simp)
    | succ l ih =>
      let n := 1+2*a*(2*l+1)
      have v1 := shift hk (su hk) n a
      have v2 := shift hk (su hk) (n+2*a) a
      rw [show 1+2*a*(2*(l+1)+1)=n+2*a+2*a by unfold n;ring]
      change V k a ∣ U k n+1 at ih
      apply (Nat.dvd_add_right (show V k a ∣ U k (n+2*a)+U k n by rw [v1];simp)).mp
      rw [show U k (n+2*a)+U k n+(U k (n+2*a+2*a)+1)=
        U k (n+2*a+2*a)+U k (n+2*a)+(U k n+1) by omega,v2]
      exact dvd_add (dvd_mul_right _ _) ih
end BitRace.Sq
