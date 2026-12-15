import BitRace.FiberRace

/-! The order of a sufficiently large generated subgroup cannot divide
both n-1 and the totient of a composite without small prime factors. -/
namespace BitRace.ShortSeeds.Gap
open Finset
variable {n T D : ℕ}

theorem nonunits (hn : 1 < n) (hT : 0 < T) (unit : Seeds n T) :
    T*(n-n.totient) ≤ n*n.size := by
  classical
  let B := (range n).filter (fun x => ¬ n.Coprime x)
  have bc : B.card = n-n.totient := by
    rw [Nat.totient_eq_card_coprime]
    have h := card_filter_add_card_filter_not (s := range n) n.Coprime
    rw [card_range] at h
    rw [add_comm] at h
    exact (Nat.sub_eq_of_eq_add h.symm).symm
  have get (x : ℕ) (h : x ∈ B) := Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp h).2
  choose! p hp using get
  let f (x : ℕ) := (p x,x / p x)
  have sub : B.card ≤ (n.primeFactors ×ˢ range (n/T)).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨pr,dv,px⟩ := hp x hx
      have gt : T < p x := by
        by_contra! le
        exact pr.coprime_iff_not_dvd.mp (unit _ pr.pos le) dv
      have h := mem_range.mp (mem_filter.mp hx).1
      have less : x / p x < n / p x := by
        apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p x))
        rwa [Nat.mul_div_cancel' px,Nat.mul_div_cancel' dv]
      exact mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,
        mem_range.mpr (less.trans_le (Nat.div_le_div_left gt.le hT))⟩
    · intro x hx y hy eq
      have v := congrArg (fun z : ℕ × ℕ => z.1*z.2) eq
      simpa only [f,Nat.mul_div_cancel' (hp x hx).2.2,Nat.mul_div_cancel' (hp y hy).2.2] using v
  rw [card_product,card_range] at sub
  rw [← bc,mul_comm]
  calc
    _ ≤ (n.primeFactors.card*(n/T))*T := Nat.mul_le_mul_right _ sub
    _ = (n/T*T)*n.primeFactors.card := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (EF.Criterion.factor_count (Nat.lt_size_self _))

theorem enough (hn : 1 < n) (hT : 0 < T) (unit : Seeds n T)
    (d : D ∣ n-1) (e : D ∣ n.totient) (big : n*n.size < T*D) : n.Prime := by
  have upper := nonunits hn hT unit
  have lt := Nat.totient_lt n hn
  apply (Nat.totient_eq_iff_prime (by omega : 0 < n)).mp
  by_contra no
  have low := Nat.le_of_dvd (by omega : 0 < n-1-n.totient) (Nat.dvd_sub d e)
  exact big.not_ge ((Nat.mul_le_mul_left _ (low.trans (Nat.sub_le_sub_right
    (Nat.sub_le n 1) n.totient))).trans upper)

end BitRace.ShortSeeds.Gap
