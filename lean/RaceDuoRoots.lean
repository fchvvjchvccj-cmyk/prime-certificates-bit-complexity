import RaceDuoBound

/-! 同一个参数同时用作乘法群的底数和二次方程的迹。
    代数闭包仅用于证明，执行只用模整数。 -/
namespace BitRace.PlusTrace.Duo

variable {K : Type} [Field K] {v w A : K} {p : ℕ}

theorem roots [IsAlgClosed K] (h₂ : (2:K)≠0) (A : K) :
    ∃ v w : K, v*w=1 ∧ v+w=A := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (A^2-4) (by decide : 0<2)
  refine ⟨(A+r)/2,(A-r)/2,?_,?_⟩
  · field_simp;linear_combination -hr
  · field_simp;ring

theorem trace_iff (h : v*w=1) (k : ℕ) : (pair (v+w) k).1=2 ↔ v^k=1 := by
  have ht : v^k*w^k=1 := by rw [← mul_pow,h,one_pow]
  rw [pair_eq h]
  change v^k+w^k=2 ↔ _
  constructor
  · intro he
    have hv : (v^k-1)^2=0 := by linear_combination v^k*he - ht
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv)
  · intro he
    rw [he,one_mul] at ht
    rw [he,ht];ring

theorem sides [Fact p.Prime] [CharP K p] (h : v*w=1)
    (he : (v+w)^p=v+w) : v^(p-1)=1 ∨ v^(p+1)=1 := by
  have hp := (Fact.out : p.Prime)
  rw [add_pow_char] at he
  have hd : v^p*w^p=1 := by rw [← mul_pow,h,one_pow]
  have ht : (v^p-v)*(v^p-w)=0 := by linear_combination v^p*he-hd+h
  rcases mul_eq_zero.mp ht with h₁|h₁
  · left
    apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one h)
    rw [← pow_succ,Nat.sub_add_cancel hp.one_lt.le,one_mul]
    exact sub_eq_zero.mp h₁
  · right;rw [pow_succ,sub_eq_zero.mp h₁,mul_comm,h]

theorem orderDiv {x : K} {d : ℕ} (he : Even d) (h : x^d=1) :
    2*orderOf (x^2) ∣ d := by
  obtain ⟨k,hk⟩ := he
  rw [← two_mul] at hk
  rw [hk,pow_mul] at h
  rw [hk]
  exact Nat.mul_dvd_mul_left _ (orderOf_dvd_of_pow_eq_one h)

abbrev Ext (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

theorem two [Fact p.Prime] (h : 2<p) : (2:Ext p)≠0 := by
  rw [← Nat.cast_ofNat (R := Ext p) (n := 2),Ne,CharP.cast_eq_zero_iff (Ext p) p]
  exact Nat.not_dvd_of_pos_of_lt (by decide) h

theorem fixed [Fact p.Prime] (a : ZMod p) :
    (algebraMap (ZMod p) (Ext p) a)^p = algebraMap (ZMod p) (Ext p) a := by
  rw [← map_pow,ZMod.pow_card]

end BitRace.PlusTrace.Duo
