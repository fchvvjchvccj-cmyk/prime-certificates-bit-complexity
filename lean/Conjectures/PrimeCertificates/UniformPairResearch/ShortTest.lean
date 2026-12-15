import Conjectures.PrimeCertificates.UniformPairResearch.PrimePowers
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Criterion

namespace UniformPair.Reduced

open Polynomial Finset

variable {F : Type} [Field F] {n p r k : ℕ}

def shifts (b r : ℕ) := min r (2*b*r.sqrt+1)

/-- 子集个数须超过下一层指数界，使用的线性因子数须小于插值点数。 -/
theorem shifts_enough {b : ℕ} (hl : side b ≤ k) (hk : k*k ≤ r) :
    2*b*k+1 < k*k ∧ 2*b*k+1 ≤ shifts b r := by
  unfold side at hl
  have lt : 2*b*k+1 < k*k := by nlinarith
  exact ⟨lt,le_min (lt.le.trans hk)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_sqrt.mpr hk)) _)⟩

/-- 若两个子集给出同一取值，将等式传播到整个网格后作插值。 -/
theorem subset_inj {m : ℕ} [Fact p.Prime] [CharP F p] (hd : p ∣ n)
    (hr : 0 < r) (hrp : r < p) (hk : k*k ≤ r) (lt : m < k*k)
    (hc : ∀ a < m, Congruence n r a) (hs : Separates (exponent n p (k := k)) r)
    {z : F} (hz : IsPrimitiveRoot z r) :
    Function.Injective (fun s : ↥(range m).powerset => value z s.val) := by
  intro s t eq
  have small (u : ↥(range m).powerset) (i : ℕ) (hi : i ∈ u.val) :
      i < m := by
    have := mem_range.mp (mem_powerset.mp u.property hi)
    omega
  have deg (u : ↥(range m).powerset) : (factors F u.val).natDegree < Fintype.card (Grid k) := by
    apply lt_of_le_of_lt ((factors_degree _).trans (card_le_card (mem_powerset.mp u.property)))
    simp only [Grid, card_range, Fintype.card_prod, Fintype.card_fin]
    omega
  let f : Grid k → F := fun x => z ^ exponent n p x
  have hf : Function.Injective f := fun _ _ he => hs ((primitive_eq hr hz).mp he)
  have ev (u : ↥(range m).powerset) (x : Grid k) :
      (factors F u.val).eval (f x) = value z u.val ^ exponent n p x :=
    factors_eval hz.pow_eq_one (fun i hi => grid_good hd (hc i (small u i hi)) x)
  have ep : factors F s.val = factors F t.val := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ hf _ (max_lt (deg s) (deg t))
    intro x
    change value z s.val = value z t.val at eq
    rw [ev s, ev t, eq]
  have lt (u : ↥(range m).powerset) (i : ℕ) (hi : i ∈ u.val) : i < p :=
    (small u i hi).trans (by omega)
  apply Subtype.ext
  ext a
  by_cases ha : a < p
  · rw [← factors_root (F := F) ha (lt s), ← factors_root (F := F) ha (lt t), ep]
  · exact iff_of_false (fun h => ha (lt s _ h)) (fun h => ha (lt t _ h))

/-- 再扩大一层时出现碰撞，从而所有子集的取值都令两种不同幂相等。 -/
theorem contradiction_grid [Fact p.Prime] [CharP F p] (hn : 2 ≤ n) (hp : p.Prime)
    (hd : p ∣ n) (hr : 0 < r) (hrp : r < p) (hk : k*k ≤ r) (hl : side n.size ≤ k)
    (hc : ∀ a < shifts n.size r, Congruence n r a) (hs : Separates (exponent n p (k := k)) r)
    {z : F} (hz : IsPrimitiveRoot z r)
    (x y : Grid (k+1)) (ne : exponent n p x ≠ exponent n p y)
    (eq : exponent n p x ≡ exponent n p y [MOD r]) : False := by
  let m := 2*n.size*k+1
  obtain ⟨lt,le⟩ := shifts_enough hl hk
  have short : ∀ i < m, Congruence n r i := fun i hi => hc i (hi.trans_le le)
  have hinj := subset_inj hd hr hrp hk lt short hs hz
  have bound (w : Grid (k+1)) :
      (X ^ exponent n p w : Polynomial F).natDegree < Fintype.card ↥(range m).powerset := by
    rw [natDegree_X_pow, Fintype.card_coe, card_powerset, card_range]
    apply (exponent_bound hn hp hd w).trans_lt
    apply Nat.pow_lt_pow_right (by decide)
    unfold m
    nlinarith
  have eval (u : ↥(range m).powerset) (w : Grid (k+1)) :
      (X ^ exponent n p w : Polynomial F).eval (value z u.val) =
      (factors F u.val).eval (z ^ exponent n p w) := by
    rw [eval_pow, eval_X]
    symm
    apply factors_eval hz.pow_eq_one
    intro a ha
    have ha' := mem_range.mp (mem_powerset.mp u.property ha)
    exact grid_good hd (short a ha') w
  have pol : (X ^ exponent n p x : Polynomial F) = X ^ exponent n p y := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ hinj _ (max_lt (bound x) (bound y))
    intro u
    rw [eval u x, eval u y, (primitive_eq hr hz).mpr eq]
  exact ne (by simpa only [natDegree_X_pow] using congrArg natDegree pol)

/-- 判据只涉及短试除、整数根和循环多项式的幂，不需要输入的因数分解。 -/
def Test (n : ℕ) : Prop :=
  2 ≤ n ∧ (∀ m ∈ Icc 2 (radius n.size), m ∣ n → m = n) ∧ NotPower n ∧
    ∀ r ∈ moduli n.size, ∀ a < shifts n.size r, Congruence n r a

theorem test_iff (n : ℕ) : Test n ↔ n.Prime := by
  constructor
  · rintro ⟨hn, small, hnp, hc⟩
    by_contra h
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ n := Nat.minFac_dvd _
    have big : radius n.size < p := by
      by_contra! le
      have eq := small p (mem_Icc.mpr ⟨hp.two_le, le⟩) hd
      exact h (eq ▸ hp)
    obtain ⟨q,hq,hdq,hne⟩ := other_prime hn h hp hd hnp
    obtain ⟨r,mem,hs⟩ := Reduced.choose hn hp hd hq hdq hne big
    obtain ⟨hr,hu⟩ := peak_range (mem_filter.mp mem).1
    obtain ⟨k,hl,hk,sep,x,y,ne,eq⟩ := last_square hr (by unfold side; omega) hs
    have hrp := hu.trans_lt big
    let : Fact p.Prime := ⟨hp⟩
    let E := AlgebraicClosure (ZMod p)
    have : NeZero (r : E) := ⟨fun e => hrp.not_ge (Nat.le_of_dvd hr
      ((CharP.cast_eq_zero_iff E p r).mp e))⟩
    obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E r
    exact contradiction_grid hn hp hd hr hrp hk hl (hc r mem) sep hz x y
      ((grid_inj hn hp hq hdq hne _).ne ne) eq
  · intro h
    refine ⟨h.two_le, ?_, prime_notPower h, fun r _ a _ => prime_congruence h r a⟩
    intro m hm hd
    obtain ⟨le,_⟩ := mem_Icc.mp hm
    exact (h.eq_one_or_self_of_dvd m hd).resolve_left (by omega)

end UniformPair.Reduced
