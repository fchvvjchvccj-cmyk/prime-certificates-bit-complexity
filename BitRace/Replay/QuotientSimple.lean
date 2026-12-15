import BitRace.Replay.QuotientTry

/-! The polynomial is uniquely determined and can be recomputed for a given input, order and evaluation point. -/
namespace BitRace.PowerClass.Scalar
open Polynomial Finset
variable {n h t c : ℕ} {P Q : ℤ[X]}

theorem same_poly (pos : 0 < h) (cop : n.Coprime h)
    (hp : Resolvent n h t P) (hq : Resolvent n h t Q) : P = Q := by
  let φ := Int.castRingHom Closure
  have inj : Function.Injective φ := Int.cast_injective
  apply Polynomial.map_injective φ inj
  apply unique_root (hp.1.map φ) (hq.1.map φ) (live pos cop)
  rw [← Polynomial.map_pow,← Polynomial.map_pow,hp.2.2,hq.2.2]

theorem exact_degree (pos : 0 < h) (cop : n.Coprime h) (ok : Resolvent n h t Q) :
    Q.natDegree = h.totient / period n h := by
  rw [← ok.2.1,Nat.mul_div_cancel _ (live pos cop)]

theorem low_degree (pos : 0 < h) (cop : n.Coprime h) (ok : Resolvent n h t Q) :
    Q.natDegree ≤ h ∧ Q.natDegree ≠ 0 := by
  have eq := ok.2.1
  have p := Nat.totient_pos.mpr pos
  have norm := exact_degree pos cop ok
  refine ⟨norm.trans_le ((Nat.div_le_self _ _).trans (Nat.totient_le h)),?_⟩
  intro zero
  rw [zero,zero_mul] at eq
  omega

theorem one_when_full (pos : 0 < h) (cop : n.Coprime h) (ok : Resolvent n h t Q)
    (full : period n h = h.totient) : Q.natDegree = 1 := by
  rw [exact_degree pos cop ok,full,Nat.div_self (Nat.totient_pos.mpr pos)]

theorem mapped_form (pos : 0 < h) (cop : n.Coprime h) (ok : Resolvent n h t Q) :
    LocalNorm.reduce Closure Q = quotient Closure n h t := by
  let : NeZero (h:Closure) := ⟨by exact_mod_cast pos.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Closure h
  apply unique_root (ok.1.map _) (quotient_monic _ _ _ _) (live pos cop)
  rw [← Polynomial.map_pow,ok.2.2]
  exact product t pos cop hz

def Reduced (n h t c : ℕ) :=
  1 < h ∧ n.Coprime h ∧ c < n ∧ ∃ Q : ℤ[X], Resolvent n h t Q ∧ Simple n c Q

theorem Reduced.toAccept (r : Reduced n h t c) : Accept n h t c := by
  obtain ⟨hi,cop,lo,_,ok,hit⟩ := r
  exact accept_of_simple ok hi cop lo hit

theorem reduced_of_prime (hp : n.Prime) (a : Accept n h t c) : Reduced n h t c := by
  obtain ⟨Q,ok⟩ := exists_resolvent (by have := a.1;omega : 0 < h) a.2.1 t
  exact ⟨a.1,a.2.1,a.2.2.1,Q,ok,simple_of_accept ok hp a⟩

theorem reduced_iff (hp : n.Prime) : Reduced n h t c ↔ Accept n h t c :=
  ⟨Reduced.toAccept,reduced_of_prime hp⟩

end BitRace.PowerClass.Scalar
