import RacePlusParameters
import BitRace.EF.Criterion.ChainBudget

/-! 先检查单个判别式。奇部用相邻迹，二幂尾段每步只需一次平方和减二。
    只在每步确实走了现有蒙哥马利控制器时收取对应的必要费用。 -/

namespace BitRace.PlusTrace

open EF.Criterion

variable {n a s u : ℕ}

def tail {R : Type} [CommRing R] (v : R) : ℕ → R
  | 0 => v
  | j+1 => (tail v j)^2-2

theorem even_step {R : Type} [CommRing R] (v : R) (j : ℕ) (hj : 0 < j) :
    (pair v (2*j)).1 = (pair v j).1^2-2 := by
  rw [pair,ite_eq_right (by omega),show 2*j/2 = j by omega]
  simp

theorem fast {R : Type} [CommRing R] (v : R) (hu : 0 < u) :
    tail (pair v u).1 s = (pair v (2^s*u)).1 := by
  induction s with
  | zero => simp [tail]
  | succ j ih =>
    rw [tail,ih,pow_succ' (2:ℕ) j,mul_assoc,even_step _ _ (by positivity)]

/-- n+1 的分解必须核对。u 为奇数，保证积的舍入方向唯一。 -/
def test (n a s u : ℕ) : Bool :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    decide (n+1 = 2^(s+2)*u ∧ n%2 = 1 ∧ u%2 = 1 ∧ u < (2^(s+2))^2) &&
      !hit n (2^(s+2)) u && decide (tail (pair (a : ZMod n) u).1 s = 0)
  else false

theorem pass (hn : n+1 = 2^(s+2)*u) (hodd : Odd n) (ho : Odd u)
    (hu : u < (2^(s+2))^2) :
    test n a s u = true ↔ n.Prime ∧ Gate n a s u := by
  have hv : 0 < u := by obtain ⟨_,hh⟩ := ho; omega
  have hn₀ : 0 < n := by obtain ⟨_,hh⟩ := hodd; omega
  have hm := Nat.odd_iff.mp hodd
  have hm' := Nat.odd_iff.mp ho
  simp only [test,dite_eq_left hn₀,Bool.and_eq_true,decide_eq_true_eq,hn,hm,hm',hu,
    and_self,true_and,Bool.not_eq_true',fast _ hv,Gate]
  exact ⟨fun h => ⟨(criterion hn hodd ho hu h.2).mpr h.1,h.2⟩,
    fun h => ⟨(criterion hn hodd ho hu h.2).mp h.1,h.2⟩⟩

theorem sound (h : test n a s u = true) : n.Prime := by
  have hh := h
  unfold test at hh
  split at hh
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨⟨⟨hn,hn',hu,hu'⟩,_⟩,_⟩ := hh
    exact ((pass hn (Nat.odd_iff.mpr hn') (Nat.odd_iff.mpr hu) hu').mp h).1
  · contradiction

theorem winners (hp : n.Prime) (hn : n+1 = 2^(s+2)*u) (hodd : Odd n) (ho : Odd u)
    (hu : u < (2^(s+2))^2) :
    ∃ f : Fin (2^s*u) → Fin n, Function.Injective f ∧ ∀ i, test n (f i).val s u = true := by
  obtain ⟨f,hi,hf⟩ := parameters hp hn
  exact ⟨f,hi,fun i => (pass hn hodd ho hu).mpr ⟨hp,hf i⟩⟩

theorem charged {K N t : ℕ} (hk : 0 < K) (hn : 0 < n) (hR : 4*n ≤ (2^K)^N)
    (hb : 65 ≤ n.size) (hs : K ≤ 20*s) (paid : s * Mont.action K N ≤ t) :
    CM.V n.size < CM.U n.size ∧ CM.U n.size < t :=
  Mont.over_limit hk hn hR hb hs paid

/-- 直接向下取整和向上取整分别漏掉一个合数。 -/
theorem rounding :
    prodGuess 4 7 = 2 ∧ 7/4 = (1:ℕ) ∧ hit 27 4 7 = true ∧
    prodGuess 4 9 = 2 ∧ (9+3)/4 = (3:ℕ) ∧ hit 35 4 9 = true := by
  have h : Nat.sqrt 9 = 3 := Nat.sqrt_eq' 3
  simp only [hit,show prodGuess 4 7 = 2 by decide,show prodGuess 4 9 = 2 by decide,
    show 7-4*2+(4*2-7) = (1:ℕ) by decide,
    show 1^2+4*2=(9:ℕ) by decide,h]
  decide

/-- 取指数 4j+5，奇部为 3。判别式为零乘积，无法预先筛出因子 5。
    仅针对未另做小素数试除且走完整个尾段的实现。 -/
theorem late (j : ℕ) :
    let F := 2^(4*j+5)
    let m := F*3-1
    5 ∣ m ∧ ¬ m.Prime ∧ Odd m ∧ 3 < F^2 ∧ m+1 = F*3 ∧
      hit m F 3 = false ∧ m.size = 4*j+7 := by
  let F : ℕ := 2^(4*j+5)
  let m := F*3-1
  have hf : 32 ≤ F := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 5 ≤ 4*j+5)
  have hm : m+1 = F*3 := by unfold m;omega
  have he : F ≡ 2 [MOD 5] := by
    unfold F
    rw [pow_add,pow_mul]
    have h := ((show 2^4 ≡ 1 [MOD 5] by decide).pow j).mul (show 2^5 ≡ 2 [MOD 5] by decide)
    rwa [one_pow,one_mul] at h
  have hd : 5 ∣ m := by
    have h := he.mul_right 3
    rw [← hm] at h
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel
      (Nat.ModEq.refl 1) (h.trans (by decide : 2*3 ≡ 0+1 [MOD 5])))
  have ho : Odd m := by
    have h : Even F := by unfold F;rw [pow_succ];exact even_two.mul_left _
    obtain ⟨k,hk⟩ := h
    exact ⟨3*k-1,by omega⟩
  have ht : prodGuess F 3 = 0 := by rw [prodGuess,Nat.div_eq_of_lt (by omega),mul_zero]
  have hh : hit m F 3 = false := by
    simp only [hit,ht,mul_zero,Nat.sub_zero,Nat.zero_sub,add_zero,Nat.sqrt_eq']
    simp
  have hs : m.size = 4*j+7 := by
    have h₁ : 4*j+6 < m.size := Nat.lt_size.mpr (by
      rw [show 4*j+6 = 4*j+5+1 by omega,pow_succ]
      change F*2 ≤ m
      omega)
    have h₂ : m.size ≤ 4*j+7 := Nat.size_le.mpr (by
      rw [show 4*j+7 = 4*j+5+2 by omega,pow_add]
      change m < F*4
      omega)
    omega
  exact ⟨hd,fun hp => by have := (Nat.dvd_prime hp).mp hd;omega,ho,show 3 < F^2 by nlinarith,hm,hh,hs⟩

/-- 对整个立方区间，按现有双栈模乘逐次做平方的阈值与奇部无关。 -/
theorem cubic_clock {K N t : ℕ} (hk : 0 < K) (hn : 0 < n) (hR : 4*n ≤ (2^K)^N)
    (hb : 65 ≤ n.size) (hw : 3*K+120 ≤ 20*n.size)
    (hs : n+1 = 2^(s+2)*u) (hu : u < (2^(s+2))^2)
    (paid : s * Mont.action K N ≤ t) :
    CM.V n.size < CM.U n.size ∧ CM.U n.size < t := by
  have hl : n.size ≤ (s+2)*3 := by
    rw [Nat.size_le,pow_mul,pow_succ']
    exact (show n < 2^(s+2)*u by omega).trans (Nat.mul_lt_mul_of_pos_left hu (by positivity))
  exact charged hk hn hR hb (by omega) paid

/-- 对上面的合数族，直接给出完整尾段接任意重放后继的下界。 -/
theorem late_clock {K N j : ℕ} (hk : 0 < K) (hj : 15 ≤ j) (hc : K ≤ 20*(4*j+3))
    (hn : n = 2^(4*j+5)*3-1) (hR : 4*n ≤ (2^K)^N)
    (tree : Replay.Tree) (z : Bits) :
    ¬ n.Prime ∧ hit n (2^(4*j+5)) 3 = false ∧
    CM.V n.size < (Sweep.timed ((4*j+3)*Mont.action K N) tree).time z := by
  subst n
  obtain ⟨_,hc₁,_,_,_,hs,hb⟩ := late j
  refine ⟨hc₁,hs,?_⟩
  rw [Sweep.timed_time]
  have hp := Nat.size_pos.mp (show 0 < (2^(4*j+5)*3-1:ℕ).size by omega)
  obtain ⟨hv,ht⟩ := charged hk hp hR (by omega) hc (le_refl _)
  exact (hv.trans ht).trans_le (by omega)

end BitRace.PlusTrace
