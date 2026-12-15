import RaceSumInterval

/-! 固定 69 段的无界参数族。只保证短多项式存在，求解与排除剩余整数根仍须付费。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}

open Quartic

set_option exponentiation.threshold 512 in
theorem scale {Q : ℕ} (hq : 1<Q) (hn : 0<n) (cap : n≤Q^100)
    (wide : 5*Q^31≤M) : n≤M*Q^69 ∧ ∀ i : ℕ, i<69 →
      ∃ z : Vec, z≠0 ∧ fits z M n ∧ height z (Q^i:ℕ) (Q^(i+1):ℕ)≤((Q^i:ℕ):ℤ)^2*M^2 ∧
        (poly z).roots.card≤4 ∧
        ∀ u : ℕ, Q^i≤u → u≤Q^(i+1) → 1+M*u ∣ n → (u:ℤ) ∈ (poly z).roots := by
  constructor
  · apply cap.trans
    rw [show 100=31+69 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  intro i _
  apply bands hq hn _ i
  calc
    _ ≤ 5^5*(Q^100)^3*Q^3 := by gcongr
    _ = 5^5*Q^303 := by ring
    _ < 5^10*Q^310 := by
      have p := Nat.pow_le_pow_right (by omega : 0<Q) (by decide : 303≤310)
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 5^5<5^10) (Nat.pow_pos (by omega : 0<Q))) (Nat.mul_le_mul_left _ p)
    _ = (5*Q^31)^10 := by ring
    _ ≤ M^10 := by gcongr

theorem requested : Nat.Prime 39367 := by
  have a : Anchor 39367 9 :=
    root (n:=39367) (q:=3) (j:=1) (by decide) (by decide) (by decide)
      18200 nine.1 nine.2.1
  have s : Signs 39367 7 := fun _ hp hd =>
    sign hp (oddPrime (by decide) hp hd) hd (by decide) (a:=17267)
      (by unfold Trace;decide +kernel)
  have data : Data 39367 9 7 55 :=
    ⟨by decide,align a s,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  apply criterion data (by decide)
  intro z
  rw [show 9*7=63 by decide,nine.2.2.2.1]
  have h := nine.2.2.2.2
  omega

theorem oldScore : total (ledger 3 (7^24) (2*7^24-1) true)=139 ∧
    total (ledger 3 7 13 true)<Nat.size 39367 ∧
    total (ledger 9 7 55 true)<Nat.size 39367 := by decide +kernel

end BitRace.OrbitEnd.Joint.SumGate
