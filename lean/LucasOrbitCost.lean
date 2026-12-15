import LucasDiff
import Mathlib.FieldTheory.Finite.Basic

/-! 在同一条平方轨道上统计所有便宜区间。
允许区间端点任取合法冗余代表，允许预定的逐时刻缩放。 -/
namespace BitRace.EF.Criterion.LucasOrbitCost
open Finset Sweep LucasSweep LucasCut LucasDiff
variable {p K N m B A G L : ℕ} [Fact p.Prime]

/-- 三模四素数上，排除正负号歧义后的起点，在任意时刻仍然互异。 -/
theorem orbit_inj (hp : p % 4 = 3) (a : ℕ) {i j : ℕ}
    (hi : i ≤ p/2) (hj : j ≤ p/2)
    (eq : (i : ZMod p)^(2^a) = (j : ZMod p)^(2^a)) : i = j := by
  have jp : j < p := by omega
  have ip : i < p := by omega
  have same (h : (i : ZMod p) = j) : i = j :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt ip jp
  induction a with
  | zero => exact same (by simpa using eq)
  | succ a ih =>
    rw [pow_succ,pow_mul,pow_mul,sq_eq_sq_iff_eq_or_eq_neg] at eq
    rcases eq with h|h
    · exact ih h
    cases a with
    | zero =>
      simp only [pow_zero,pow_one] at h
      have he : ((i+j : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add,h,neg_add_cancel]
      have hz := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (by omega : i+j < p),ZMod.val_zero] at hz
      omega
    | succ a =>
      by_cases z : (j : ZMod p) = 0
      · apply ih
        rw [h,z,zero_pow (by positivity : 2^(a+1) ≠ 0),neg_zero]
      have nz : (i : ZMod p) ≠ 0 := by
        intro v
        rw [v,zero_pow (by positivity : 2^(a+1) ≠ 0)] at h
        exact (neg_ne_zero.mpr (pow_ne_zero _ z)) h.symm
      let k := p/2
      have hk : Odd k := ⟨p/4,by unfold k; omega⟩
      have one (x : ZMod p) (hx : x ≠ 0) : (x^(2^(a+1)))^k = 1 := by
        rw [← pow_mul,pow_succ,mul_assoc,show 2*k = p-1 by unfold k; omega,
          mul_comm,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow]
      let _ : Fact (2 < p) := ⟨by omega⟩
      have he := one i nz
      rw [h,hk.neg_pow,one _ z] at he
      exact (ZMod.neg_one_ne_one he).elim

variable (d : Codec K) (W : RelationAt (bits K)) (N p : ℕ) [Fact p.Prime]
    (R : ℕ → ZMod p)

/-- 包含存在某种便宜实现的所有起点，无需事先固定程序的分段。 -/
def Cheap (a g v : ℕ) : Prop :=
  ∃ x y : ℕ, x < 2*p ∧ y < 2*p ∧
    (x : ZMod p) = R a * (v : ZMod p)^(2^a) ∧
    (y : ZMod p) = R (a+g) * (v : ZMod p)^(2^(a+g)) ∧
    W (ready d N x p) (ready d N y p)

noncomputable def lucky (a g : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (p/2)).filter (Cheap d W N p R a g)

variable {W N p}
theorem few (hp : p % 4 = 3) (unit : ∀ a, R a ≠ 0)
    (cap : Capacity W m B) (hm : m ≤ N) (hR : 4*p ≤ (2^K)^N)
    (ha : 2*p ≤ A*(2^K)^m) (a g : ℕ) (hg : 0 < g) :
    #(lucky d W N p R a g) ≤ B*A + (2^g-1)*(2*(2^K)^m)^2 := by
  classical
  let s := lucky d W N p R a g
  have spec (v : ℕ) (hv : v ∈ s) : Cheap d W N p R a g v :=
    (mem_filter.mp hv).2
  choose! x y ok using spec
  have half (v : ℕ) (hv : v ∈ s) : v ≤ p/2 :=
    (mem_Icc.mp (mem_filter.mp hv).1).2
  have uniq (v w : ℕ) (hv : v ∈ s) (hw : w ∈ s)
      (e : (x v : ZMod p) = x w) : v = w := by
    rw [(ok v hv).2.2.1,(ok w hw).2.2.1] at e
    exact orbit_inj hp a (half v hv) (half w hw) (mul_left_cancel₀ (unit a) e)
  let t := s.image x
  have ht : #t = #s := card_image_of_injOn fun v hv w hw e =>
    uniq v w hv hw (congrArg Nat.cast e)
  have inj (u v : ℕ) (hu : u ∈ t) (hv : v ∈ t) (e : (u : ZMod p) = v) : u = v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact congrArg x (uniq i j hi hj e)
  let D := R a ^ (2^g) / R (a+g)
  have works (u : ℕ) (hu : u ∈ t) :
      ∃ z : ℕ, z < 2*p ∧ W (ready d N u p) (ready d N z p) ∧ D*z = (u : ZMod p)^(2^g) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨_,hy,ex,ey,hw⟩ := ok i hi
    refine ⟨y i,hy,hw,?_⟩
    rw [ex,ey,pow_add,pow_mul,mul_pow,← mul_assoc,div_mul_cancel₀ _ (unit _)]
  choose! z hz using works
  have small (u : ℕ) (hu : u ∈ t) : u < A*(2^K)^m := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (ok i hi).1.trans_le ha
  have cover := buckets d cap hm hR t z small (fun u hu => ⟨(hz u hu).1,(hz u hu).2.1⟩)
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 :=
      fun h => absurd (Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
        (by omega)
    simpa using h
  have col := collisions_inj t inj (show 0 < (2^K)^m by positivity)
    (show 2 ≤ 2^g from Nat.pow_le_pow_right (by decide : 0 < 2) hg)
    (by push_cast; exact pow_ne_zero _ h2) D z (fun u hu => (hz u hu).2.2)
  have en := (energy t z _).trans (Nat.mul_le_mul cover (Nat.add_le_add_left col _))
  rw [← show #t = #(lucky d W N p R a g) from ht]
  by_contra! h
  nlinarith only [en,Nat.mul_lt_mul_of_pos_right h (show 0 < #t by omega),
    Nat.mul_le_mul_right ((2^g-1)*(2*(2^K)^m)^2) (show B*A ≤ #t by omega)]

end BitRace.EF.Criterion.LucasOrbitCost
