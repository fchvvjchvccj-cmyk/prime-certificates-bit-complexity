import LucasNormTwo
/-! 奇块不必分解，允许局部实际阶依赖于素因子。 -/
namespace LucasTwoHidden
open LucasNormTwo BitRace.Hidden
variable {n p s k : ℕ}

theorem factor (hp : p.Prime) (gt : 3<p) (dv : p ∣ n)
    (con : n ≡ 1 [MOD 3]) (split : n+1=2^(s+3)*(2*k+1))
    (U V : ZMod n) (norm : U^2-3*V^2= -2)
    (ok : W (D (-2*U^2-2) (2^(s+2))) k=0) :
    ∃ e : ℕ, 1<e ∧ e ∣ 2*k+1 ∧
      (p ≡ 1 [MOD 6*(2^(s+3)*e)] ∨ p ≡ n [MOD 6*(2^(s+3)*e)]) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let g := (algebraMap (ZMod p) K).comp (ZMod.castHom dv (ZMod p))
  have two : (2:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=2),Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)
  have th : (3:K)≠0 := by
    rw [←Nat.cast_ofNat (R:=K) (n:=3),Ne,CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) gt
  have nm := congrArg g norm
  simp only [map_sub,map_pow,map_mul,map_ofNat,map_neg] at nm
  obtain ⟨d,sq⟩ := IsAlgClosed.exists_pow_nat_eq (3:K) (by decide : 0<2)
  have tr := trace two sq nm
  have t := congrArg g ok
  rw [(mapTrace g _ _).2,(mapTrace g _ _).1,map_sub,map_mul,map_neg,map_ofNat,map_pow,
    ←tr.2.2,map_zero] at t
  have nz : ((2*k+1:ℕ):K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    intro z
    have a : p ∣ n+1 := split.symm ▸ dvd_mul_of_dvd_right z _
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub a dv)
  obtain ⟨e,ee,de,o⟩ := traceOrder tr.2.1 (by intro h;apply two;linear_combination -h) nz t
  refine ⟨e,ee,de,?_⟩
  have fu (a : ZMod n) : g a^p=g a := by simp [g,← map_pow,ZMod.pow_card]
  have h8 : 8 ∣ 2^(s+3)*e := dvd_mul_of_dvd_left (show 2^3 ∣ 2^(s+3) from
    pow_dvd_pow _ (by omega)) _
  have cp : Nat.Coprime 3 (2^(s+3)*e) := by
    have cn : Nat.Coprime 3 (n+1) := by
      rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
      have : n%3=1 := con
      omega
    rw [split] at cn
    exact cn.of_dvd_right (mul_dvd_mul_left _ de)
  have nn : 0<n := by
    have := Nat.le_of_dvd (by positivity : 0<2^(s+3)*e) h8
    have a : 2^(s+3)*e ∣ n+1 := by rw [split];exact mul_dvd_mul_left _ de
    have := Nat.le_of_dvd (by omega : 0<n+1) a
    omega
  apply localDir two th (fu U) (fu V) sq nm o (by positivity) h8 (Nat.le_of_dvd nn dv) con cp
  obtain ⟨a,eq⟩ := de
  have ha : Odd a := (Nat.odd_mul.mp (eq ▸ show Odd (2*k+1) from ⟨k,rfl⟩ : Odd (e*a))).2
  obtain ⟨j,rfl⟩ := ha
  exact ⟨j, by rw [split,eq,mul_assoc]⟩
end LucasTwoHidden
