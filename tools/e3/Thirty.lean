import BitRace.Replay.Composite.WideGap
import BitRace.Replay.Barriers

/-! 将三十次幂拆成至多八次的因子，限制首素因子请求的加法链长度。 -/
namespace BitRace.Replay.Composite.Thirty
open Spaced

variable {x p q t n i : ℕ}

/-- 合并三对低次分圆因子，仅分开十五次和三十次分圆多项式。 -/
theorem split_bound (hx : 8 ≤ x) (hq : q.Prime) (hd : q ∣ x^30-1) :
    q < 2*x^8 := by
  have step (j : ℕ) : 8*x^j ≤ x^(j+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hx
  have h₁ := step 1
  rw [pow_one] at h₁
  have h₂ := step 2
  have h₃ := step 3
  have h₄ := step 4
  have h₅ := step 5
  have h₆ := step 6
  have h₇ := step 7
  norm_num only [Nat.reduceAdd] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  let A := x^6-1
  let B := x^8+x^6+x^4+x^2+1
  let D := x^8+x^5+x^3+1-(x^7+x^4+x)
  let E := x^8+x^7+x+1-(x^5+x^4+x^3)
  have ha : 1 ≤ x^6 := by omega
  have hd' : x^7+x^4+x ≤ x^8+x^5+x^3+1 := by omega
  have he : x^5+x^4+x^3 ≤ x^8+x^7+x+1 := by omega
  have eq : x^30-1 = A*B*D*E := by
    have ht : 1 ≤ x^30 := Nat.one_le_pow _ _ (by omega)
    unfold A B D E
    zify [ht,ha,hd',he]
    ring
  rw [eq] at hd
  have use (y : ℕ) (hy : 0 < y) (hb : y < 2*x^8) (dv : q ∣ y) :=
    (Nat.le_of_dvd hy dv).trans_lt hb
  rcases hq.dvd_mul.mp hd with h|h
  · rcases hq.dvd_mul.mp h with h|h
    · rcases hq.dvd_mul.mp h with h|h
      · exact use A (by unfold A; omega) (by unfold A; omega) h
      · exact use B (by unfold B; omega) (by unfold B; omega) h
    · exact use D (by unfold D; omega) (by unfold D; omega) h
  · exact use E (by unfold E; omega) (by unfold E; omega) h

def number (t p : ℕ) := rep (2^(120*t)) p

theorem bits (ht : 0 < t) (hp : 3 ≤ p) :
    (number t p).size = 120*t*(p-1)+1 := size_eq (by omega) (by omega)

variable {k d : ℕ}

theorem factor_cap (hk : 0 < k) (hp : 3 ≤ p) (hD : 3 ≤ d)
    (heq : k*(p-1) = d*30) (hq : q.Prime)
    (hd : q ∣ rep (2^k) p - 1) : q < 2^(d*8+1) := by
  let X := 2^k
  let x := 2^d
  have hx : 8 ≤ x := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hD
  have hx' : 1 < X := one_lt_pow₀ (by decide) (by omega)
  have hn : rep (2^k) p - 1 = X*rep X (p-1) := by
    change rep X p - 1 = _
    conv => lhs; arg 1; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
    rw [rep,Nat.add_sub_cancel]
  have he : X^(p-1) = x^30 := by
    unfold X x
    rw [← pow_mul,← pow_mul]
    rw [heq]
  rw [hn] at hd
  rw [pow_succ',pow_mul]
  change q < 2*x^8
  rcases hq.dvd_mul.mp hd with h|h
  · have h₁ := Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow h)
    have h₂ : 1 < x^8 := one_lt_pow₀ (by omega) (by decide)
    omega
  apply split_bound hx hq
  rw [← he,← geom hx',Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_right h _

/-- 奇数 n 的最高位在减一后保留。 -/
theorem high (hk : 0 < k) (hp : 3 ≤ p) :
    2^(k*(p-1)) ≤ rep (2^k) p - 1 := by
  let X := 2^(k)
  have hX : 1 < X := one_lt_pow₀ (by decide) (by omega)
  rw [pow_mul]
  change X^(p-1) ≤ rep X p - 1
  have eq : rep X p - 1 = X * rep X (p-1) := by
    conv => lhs; arg 1; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
    rw [rep,Nat.add_sub_cancel]
  rw [eq]
  have h := Nat.mul_le_mul_left X (bounds hX (show 1 ≤ p-1 by omega)).1
  rwa [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p-1)] at h

/-- 只要求目标指数出现在链上，不要求链含主幂或其他商。 -/
theorem index_general (hk : 0 < k) (hp : 3 ≤ p) (hD : 3 ≤ d)
    (heq : k*(p-1) = d*30) (hq : q.Prime)
    (hd : q ∣ rep (2^k) p - 1) {v : List ℕ} (hv : Chain v)
    (hi : v[i]? = some ((rep (2^k) p-1)/q)) :
    11*((rep (2^k) p).size-1) ≤ 15*i := by
  have h := hv.exponent_le _ _ hi
  have hu : 2^(k*(p-1)) < 2^(d*8+1+i) := by
    rw [pow_add]
    calc
      _ ≤ rep (2^k) p - 1 := high hk hp
      _ = q*((rep (2^k) p-1)/q) := (Nat.mul_div_cancel' hd).symm
      _ ≤ q*2^i := Nat.mul_le_mul_left _ h
      _ < _ := Nat.mul_lt_mul_of_pos_right (factor_cap hk hp hD heq hq hd) (by positivity)
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hu
  rw [size_eq hk (by omega),Nat.add_sub_cancel]
  omega

theorem index_bound (ht : 0 < t) (hp : 3 ≤ p) (hq : q.Prime)
    (hd : q ∣ number t p - 1) {v : List ℕ} (hv : Chain v)
    (hi : v[i]? = some ((number t p-1)/q)) :
    11*((number t p).size-1) ≤ 15*i := by
  have hd' : 3 ≤ 4*t*(p-1) := by
    have := Nat.mul_le_mul (show 4 ≤ 4*t by omega) (show 1 ≤ p-1 by omega)
    omega
  exact index_general (by omega : 0 < 120*t) hp hd' (by ring) hq hd hv hi

theorem length_bound (ht : 0 < t) (hp : 3 ≤ p) (hq : q.Prime)
    (hd : q ∣ number t p - 1) {v : List ℕ} (hv : Chain v)
    (hm : (number t p-1)/q ∈ v) :
    11*((number t p).size-1) ≤ 15*(v.length-1) := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hm
  have := (List.getElem?_eq_some_iff.mp hi).choose
  have := index_bound ht hp hq hd hv hi
  omega

/-- 允许最多 ⌊b/30⌋ 次不写完整余数，即使这些位置完全免费仍然超时。 -/
theorem cost {b C W : ℕ} (hb : 300 ≤ b) (hc : C ≤ b)
    (hi : 11*(b-1) ≤ 15*i) (hw : b*(i-b/30) ≤ W) :
    CM.V b + C < W := by
  have h : 2*b+27 < 3*(i-b/30) := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_left h (show 0 < b by omega)
  have h₂ := CM.U_upper b
  have h₃ := CM.V_le_U b
  nlinarith only [h₁,h₂,h₃,hc,hw]

end BitRace.Replay.Composite.Thirty
