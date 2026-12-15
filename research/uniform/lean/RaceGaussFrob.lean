import RaceGaussClock

/-! 特征取正指数，零点延拓为零。换元作用于完整剩余系。 -/
namespace BitRace.Gauss
open Finset
variable {K : Type} [Field K] {p l : ℕ} [Fact l.Prime] {z : K} {χ : ZMod l → K}

def tau (χ : ZMod l → K) (z : K) := ∑ x, χ x*z^x.val

theorem reindex {M : ℕ} (hp : (M:ZMod l)≠0) (hz : z^l=1)
    (mul : ∀ a b, χ (a*b)=χ a*χ b)
    (f : tau χ z ^ M=∑ x : ZMod l, (χ x*z^x.val)^M) :
    χ M ^ M * tau χ z ^ M = tau (fun x => χ x ^ M) z := by
  rw [f,mul_sum]
  conv_rhs => unfold tau;rw [←Equiv.sum_comp (Equiv.mulRight₀ (M:ZMod l) hp)]
  apply sum_congr rfl
  intro x _
  have e : x.val*M ≡ (x*M : ZMod l).val [MOD l] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  change _ = χ (x*M)^M*z^(x*M : ZMod l).val
  rw [mul,mul_pow,mul_pow,←pow_mul,pow_eq_pow_of_modEq e hz];ring

theorem twist [Fact p.Prime] [CharP K p] (hp : (p:ZMod l)≠0) (hz : z^l=1)
    (mul : ∀ a b, χ (a*b)=χ a*χ b) (zero : χ 0=0)
    (ord : ∀ x, x≠0 → χ x^7=1) (dir : p ≡ 6 [MOD 7]) :
    tau χ z ^ p = χ p*tau (fun x => χ x^6) z := by
  have u := reindex hp hz mul (sum_pow_char p _ _)
  have h : (fun x => χ x^p)=(fun x => χ x^6) := by
    funext x
    by_cases e : x=0
    · rw [e,zero,zero_pow (Fact.out : p.Prime).ne_zero,zero_pow (by decide : 6≠0)]
    · exact pow_eq_pow_of_modEq dir (ord x e)
  rw [h] at u
  rw [←u,←mul_assoc,←pow_succ',
    pow_eq_pow_of_modEq (show p+1 ≡ 7 [MOD 7] from dir.add_right 1) (ord _ hp),ord _ hp,one_mul]

theorem triple [Fact p.Prime] [CharP K p] (hp : ((p^3:ℕ):ZMod l)≠0) (hz : z^l=1)
    (mul : ∀ a b, χ (a*b)=χ a*χ b) :
    χ ((p^3:ℕ):ZMod l)^(p^3)*tau χ z^(p^3)=tau (fun x => χ x^(p^3)) z :=
  reindex hp hz mul (sum_pow_char_pow p 3 _ _)

end BitRace.Gauss
