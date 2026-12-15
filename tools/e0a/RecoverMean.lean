import RecoverLoss

/-! 重素数按二重平移捕获，平方自由情形取全体素数上的平均。 -/
namespace BitRace.Recover
open Finset

theorem repeated {C H t a d : ℕ} {z : ℤ} {A : ℕ → ℤ}
    (dv : (H*t+1)^2 ∣ C) (inv : (C:ℤ) ∣ H*z+1)
    (ac : ∀ i ≤ d, (C:ℤ)^(a-i/2) ∣ A i) :
    ((H*t+1:ℕ):ℤ)^(2*a) ∣ ∑ i ∈ range (d+1), A i*((t:ℤ)-z)^i := by
  have dm := center (dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) dv) inv
  have dc : ((H*t+1:ℕ):ℤ)^2 ∣ (C:ℤ) := by exact_mod_cast dv
  apply dvd_sum
  intro i hi
  have ha := dvd_trans (pow_dvd_pow_of_dvd dc (a-i/2)) (ac i (Nat.le_of_lt_succ (mem_range.mp hi)))
  refine dvd_trans ?_ (mul_dvd_mul ha (pow_dvd_pow_of_dvd dm i))
  rw [← pow_mul,← pow_add]
  exact pow_dvd_pow _ (by omega)

def score (a b x u : ℚ) := 2*a*x-a^2+2*b*(x-2/9-u)-7/9*b^2-(x-2/9)

theorem meanScore (n : ℕ) (x u : ℕ → ℚ) (a b s : ℚ)
    (hx : ∑ i ∈ range n, x i = 1) (hu : ∑ i ∈ range n, u i ≤ s)
    (hb : 0 ≤ b)
    (pos : 0 < 2*a-n*a^2+2*b*(1-n*(2/9)-s)-n*(7/9*b^2)-(1-n*(2/9))) :
    ∃ i < n, 0 < score a b (x i) (u i) := by
  by_contra! bad
  have h : (∑ i ∈ range n, score a b (x i) (u i)) ≤ 0 :=
    sum_nonpos (fun i hi => bad i (mem_range.mp hi))
  simp only [score,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,
    nsmul_eq_mul,hx] at h
  nlinarith [mul_le_mul_of_nonneg_left hu hb]

theorem pairScore (s : ℚ) :
    score (1/2) ((5-9*s)/14) (1/2) (s/2) =
      ((5-9*s)^2-7)/252 := by unfold score; ring

theorem tripleScore (s : ℚ) :
    score (1/3) ((1-3*s)/7) (1/3) (s/3) =
      (1-3*s)^2/63 := by unfold score; ring

theorem fourScore (s : ℚ) : score (1/4) 0 (1/4) s = 5/144 := by
  unfold score
  ring

theorem scan {C d U V B W : ℕ}
    (u : 1 ≤ U) (v : 1 ≤ V) (p : 1 ≤ d) (w : 1 ≤ W) (large : 1<B*W^2)
    (eq : C=(1+U*d)*(1+V*B*W^2*d)) (j : 1 ≤ B) :
    U*V*B*(W*d)^2 ≤ C ∧ C < U*V*B*(W*(d+1))^2 := by
  let T := V*B*W^2
  have lt : 0<T := by unfold T; positivity
  have l1 : U*d ≤ U*T*d := by nlinarith [Nat.mul_le_mul_right d (show U≤U*T by nlinarith)]
  have l2 : T*d ≤ U*T*d := by nlinarith [Nat.mul_le_mul_right d (show T≤U*T by nlinarith)]
  have pc : 0<U*T := by positivity
  have pc' : 1<U*T ∨ U*T=1 := by omega
  rcases pc' with big|small
  · rw [eq]
    change _ ≤ (1+U*d)*(1+T*d) ∧ (1+U*d)*(1+T*d)<_
    have f (x : ℕ) : U*V*B*(W*x)^2=U*T*x^2 := by unfold T; ring
    rw [f,f]
    constructor <;> nlinarith
  · have h : 1 < T := by unfold T; nlinarith
    nlinarith

end BitRace.Recover
