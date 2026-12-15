import RaceJointGate

/-! 对 H 的全部素因子检查降阶。所有差值只作一次乘积互素检查。 -/
namespace BitRace.OrbitEnd.Joint
open PlusTrace

variable {n H a p : ℕ} {L : List ℕ}

theorem cover (prime : p.Prime) (fac : ∀ u ∈ L, Nat.Prime u) (dv : p ∣ L.prod) :
    p ∈ L := by
  induction L with
  | nil => exact False.elim (prime.not_dvd_one dv)
  | cons u L ih =>
    rw [List.prod_cons,prime.dvd_mul] at dv
    rcases dv with h|h
    · have e := ((Nat.dvd_prime (fac u List.mem_cons_self)).mp h).resolve_left prime.ne_one
      exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons_of_mem _ (ih (fun v hv => fac _ (List.mem_cons_of_mem _ hv)) h)

theorem exactOrder {K : Type} [Field K] {x : K} (top : x^H=1)
    (eq : L.prod=H) (fac : ∀ u ∈ L, Nat.Prime u)
    (test : ∀ u ∈ L, x^(H/u)≠1) : orderOf x=H := by
  obtain ⟨m,hm⟩ := orderOf_dvd_of_pow_eq_one top
  by_contra bad
  have ne : m≠1 := by intro h;rw [h,mul_one] at hm;exact bad hm.symm
  obtain ⟨u,hu,du⟩ := Nat.exists_prime_and_dvd ne
  have mem : u ∈ L := cover hu fac (by rw [eq,hm];exact dvd_mul_of_dvd_right du _)
  apply test u mem
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [hm, Nat.mul_div_assoc _ du]
  exact dvd_mul_right _ _

def delta (n H a u : ℕ) := (pair (a:ZMod n) (H/u)).1-2

theorem eachUnit (hu : IsUnit (L.map (delta n H a)).prod) :
    ∀ u ∈ L, IsUnit (delta n H a u) := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [List.map_cons,List.prod_cons,IsUnit.mul_iff] at hu
    intro u h
    rcases List.mem_cons.mp h with rfl|mem
    · exact hu.1
    · exact ih hu.2 u mem

def Full (n H a : ℕ) (L : List ℕ) :=
  1<H ∧ L.prod=H ∧ (∀ u ∈ L, Nat.Prime u) ∧ (pair (a:ZMod n) H).1=2 ∧
    IsUnit (L.map (delta n H a)).prod

end BitRace.OrbitEnd.Joint
