import RaceBandResidue

/-! 同一个六次单位根条件用于前驱底数和后继迹根的平方。
    只沿三进赋值提升，不要求证明余下奇部的分解。 -/
namespace BitRace.PlusTrace.Lift

variable {K : Type} [Field K] {x y : K} {r j k s w : ℕ}

theorem ternary (h : (x^(3^r*j))^3 = 1) (ne : x^(3^r*j) ≠ 1)
    (hk : x^k = 1) : 3^(r+1) ∣ k := by
  induction r generalizing x k with
  | zero =>
    have hd := orderOf_dvd_of_pow_eq_one h
    have he := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left
      (fun h => ne (orderOf_eq_one_iff.mp h))
    rw [pow_one,← he]
    apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul,mul_comm,pow_mul,hk,one_pow]
  | succ r ih =>
    have hd := orderOf_dvd_of_pow_eq_one h
    have he := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).resolve_left
      (fun h => ne (orderOf_eq_one_iff.mp h))
    have ht : 3 ∣ k := by
      rw [← he]
      apply orderOf_dvd_of_pow_eq_one
      rw [← pow_mul,mul_comm,pow_mul,hk,one_pow]
    obtain ⟨l,rfl⟩ := ht
    rw [pow_succ' 3 (r+1)]
    apply Nat.mul_dvd_mul_left
    rw [pow_succ' 3 r,mul_assoc,pow_mul] at h ne
    exact ih h ne (by rw [← pow_mul,hk])

theorem six (h₂ : (2:K) ≠ 0) (h₃ : (3:K) ≠ 0)
    (h : let z := x^(2^(s+1)*(3^r*w)); z^2+1=z) (hk : x^k = 1) :
    2^(s+2)*3^(r+1) ∣ k := by
  let z := x^(2^(s+1)*(3^r*w))
  change z^2+1=z at h
  have hc : z^3 = -1 := by linear_combination (z+1)*h
  have hn : z^2 ≠ 1 := by
    intro h₁
    have hz : z=2 := by linear_combination h₁-h
    rw [hz] at h₁
    exact h₃ (by linear_combination h₁)
  have hc' : (z^2)^3 = 1 := by rw [← pow_mul,mul_comm,pow_mul,hc];ring
  have hneg : x^(2^(s+1)*(3^r*w*3)) = -1 := by
    rw [← mul_assoc,pow_mul];exact hc
  have hs : z^2 = x^(3^r*(2^(s+1)*w*2)) := by unfold z;rw [← pow_mul];congr 1;ring
  rw [hs] at hc' hn
  exact (((show Nat.Coprime 2 3 by decide).pow_left (s+2)).pow_right (r+1)).mul_dvd_of_dvd_of_dvd
    (dyadic h₂ hneg hk) (ternary hc' hn hk)

theorem squareRoot (hi : x*y=1) (h : (x+y)^2=3) : (x^2)^2+1=x^2 := by
  linear_combination x^2*h-(2*x^2+x*y+1)*hi

theorem triple (hi : x*y=1) : x^3+y^3=(x+y)*((x+y)^2-3) := by
  linear_combination -3*(x+y)*hi

end BitRace.PlusTrace.Lift
