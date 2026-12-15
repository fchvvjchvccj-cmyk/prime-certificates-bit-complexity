import BitRace.EF.Criterion.MontBack
import BitRace.EF.Criterion.ProductTime

/-! 把两趟扫描拼成标准模乘帧的单轮转移。x 在回程中右移，
    另有一个单热点标记向高位移动，最后一轮自行结束。 -/

namespace BitRace.EF.Criterion.Mont

open MulDigit Sweep

variable {K x y n t m N i : ℕ}

def frame (e : Lane K ≃ Column (width K)) (N x y n i : ℕ) :=
  rows e N (x/(2^K)^i) y n (running K n x y i) (2^i)

theorem single (e : Lane K ≃ Column (width K))
    (hx : x < (2^K)^N) (hy : y < (2^K)^N) (hn : n < (2^K)^N)
    (ht : t < (2^K)^N) (hm : m < 2^N) :
    let v := both (Mont.rule e) (initial K) (rows e N x y n t m)
    v.2 = rows e N (x/2^K) y n (raw K n x y t / 2^K) (2*m) ∧
      v.1.mark.toNat = (2*m)/2^N := by
  let g := walk (forward e) (initial K) (rows e N x y n t m)
  obtain ⟨hw,hc,hmark,hp⟩ := pass e (head K x y n t m) hy hn ht hm
  simp only [initial, Fin.val_zero, Bool.toNat_false, zero_add] at hw hc hmark hp
  have hw' : g.2 = rows e N x y n (raw K n x y t) (2*m) := hw
  have hc' : digit K g.1.carry.val = digit K (raw K n x y t / (2^K)^N) := congrArg (digit K) hc
  have hp' : g.1.prior = digit K (x/(2^K)^N) := by
    rw [Nat.div_eq_of_lt hx]
    exact hp
  have h := roll e hc' hp' y n (2*m)
  let w := walk (reverse e) g.1 (Sweep.flip g.2)
  change Sweep.flip w.2 = _ ∧ w.1.mark.toNat = _
  unfold w
  rw [hw']
  exact ⟨h.1, (congrArg Bool.toNat h.2.1).trans hmark⟩

theorem round (e : Lane K ≃ Column (width K)) (hn : 0 < n)
    (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n) (hy : y < 2*n) (hi : i < N) :
    let v := both (Mont.rule e) (initial K) (Mont.frame e N x y n i)
    v.2 = Mont.frame e N x y n (i+1) ∧ (v.1.mark = true ↔ i+1=N) := by
  have h₀ := running_lt hn K x y i
  have h₁ : x/(2^K)^i < (2^K)^N := (Nat.div_le_self _ _).trans_lt (by omega)
  obtain ⟨hw,hm⟩ := single (x := x/(2^K)^i) (n := n) (t := running K n x y i) (y := y)
    e h₁ (by omega) (by omega) (by omega) (Nat.pow_lt_pow_right (by decide) hi)
  unfold Mont.frame
  dsimp only
  rw [hw,running, pow_succ (2^K), ← Nat.div_div_eq_div_mul, pow_succ' 2, ← Bool.toNat_eq_one, hm]
  refine ⟨rfl,?_⟩
  rw [← pow_succ' 2]
  rcases (show i+1 ≤ N from hi).eq_or_lt with h | h
  · rw [h,Nat.div_self (by positivity)]
    simp
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
    omega

theorem zero_mark (e : Lane K ≃ Column (width K)) (N x y n t : ℕ) :
    rows e N x y n t (2^N) = rows e N x y n t 0 := by
  induction N generalizing x y n t with
  | zero => rfl
  | succ N ih =>
    simp only [rows,pow_succ',Nat.mul_div_cancel_left _ (show 0 < 2 by decide),
      Nat.zero_div,ih,lane,Nat.mul_mod_right]

theorem finish (e : Lane K ≃ Column (width K)) (y n : ℕ) (hx : x < (2^K)^N) :
    Mont.frame e N x y n N = rows e N 0 y n (running K n x y N) 0 := by
  rw [Mont.frame, Nat.div_eq_of_lt hx, zero_mark]

end BitRace.EF.Criterion.Mont
