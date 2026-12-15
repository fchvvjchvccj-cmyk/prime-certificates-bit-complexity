import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Criterion

namespace UniformPair

open Polynomial Finset

abbrev Row (r : ℕ) := Fin r → ℕ

/-- 先把本层系数存入数组，下一次卷积只查数组，不重复展开递归计算。 -/
def save {r : ℕ} (f : Row r) : Row r := (Vector.ofFn f).get

theorem save_eq {r : ℕ} (f : Row r) : save f = f := by
  funext i
  simp [save]

variable {r n : ℕ}

def lin (n r a e : ℕ) : Row r := save fun t =>
  ((if t.val = (e % r) then 1 else 0) +
    (if t.val = 0 then n - (a % n) else 0)) % n

def conv (n : ℕ) (x y : Row r) : Row r := save fun t =>
  (∑ i : Fin r, ∑ j : Fin r,
    if t.val = (i.val+j.val) % r then x i * y j else 0) % n

def power (n : ℕ) (x : Row r) : ℕ → Row r :=
  Nat.binaryRec (motive := fun _ => Row r) (lin n r 0 0)
    (fun b _ y => let s := conv n y y; if b then conv n s x else s)

noncomputable def poly (n : ℕ) (x : Row r) : Polynomial (ZMod n) :=
  ∑ i : Fin r, C (x i : ZMod n) * X ^ i.val

noncomputable def red (n r : ℕ) := AdjoinRoot.mk (X ^ r - 1 : Polynomial (ZMod n))

theorem red_pow (n r e : ℕ) :
    red n r (X ^ (e % r)) = red n r (X ^ e) := by
  have eq : (red n r X) ^ r = 1 := by
    have h : red n r (X ^ r - 1) = 0 := AdjoinRoot.mk_self
    rwa [map_sub, map_pow, map_one, sub_eq_zero] at h
  rw [map_pow, map_pow]
  calc
    _ = red n r X ^ (e % r) * (red n r X ^ r) ^ (e / r) := by simp [eq]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem red_single (n : ℕ) (hr : 0 < r) (e : ℕ) (c : ZMod n) :
    red n r (∑ t : Fin r, C (if t.val = (e % r) then c else 0) * X ^ t.val) =
      red n r (C c * X ^ e) := by
  let u : Fin r := ⟨_, Nat.mod_lt e hr⟩
  rw [sum_eq_single u]
  · change red n r (C (if (e % r) = (e % r) then c else 0) * X ^ (e % r)) = _
    simp only [ite_true, map_mul, red_pow]
  · intro t _ hne
    have ne : t.val ≠ (e % r) := fun h => hne (Fin.ext h)
    simp [ne]
  · simp

theorem red_lin (hn : 0 < n) (hr : 0 < r) (a e : ℕ) :
    red n r (poly n (lin n r a e)) = red n r (X ^ e - C (a : ZMod n)) := by
  have minus : ((n - (a % n) : ℕ) : ZMod n) = -(a : ZMod n) := by
    rw [Nat.cast_sub (Nat.mod_lt a hn).le, ZMod.natCast_mod, CharP.cast_eq_zero, zero_sub]
  unfold poly lin
  rw [save_eq]
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    minus, map_add, add_mul, sum_add_distrib]
  rw [red_single n hr e 1]
  have s := red_single n hr 0 (-(a : ZMod n))
  rw [Nat.zero_mod, pow_zero, mul_one] at s
  rw [s, ← map_add, map_one, one_mul, map_neg, ← sub_eq_add_neg]

theorem red_conv (n : ℕ) (hr : 0 < r) (x y : Row r) :
    red n r (poly n (conv n x y)) = red n r (poly n x) * red n r (poly n y) := by
  unfold poly conv
  rw [save_eq, ← map_mul, sum_mul]
  simp only [ZMod.natCast_mod, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero,
    map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have s := red_single n hr (i.val+j.val) ((x i : ZMod n) * y j)
  rw [map_sum, map_mul C, pow_add] at s
  rw [s]
  simp only [map_mul]
  ring

theorem red_power (hn : 0 < n) (hr : 0 < r) (x : Row r) (m : ℕ) :
    red n r (poly n (power n x m)) = red n r (poly n x) ^ m := by
  induction m using Nat.binaryRec' with
  | zero =>
    rw [power, Nat.binaryRec_zero, red_lin hn hr]
    simp
  | bit b m h ih =>
    unfold power at *
    rw [Nat.binaryRec_eq _ _ (.inr h), Nat.bit_val, pow_add, mul_comm 2, pow_mul]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte,
      red_conv n hr, ih, pow_zero, pow_one, pow_two, mul_one]

theorem poly_small (n : ℕ) (hr : 0 < r) (x : Row r) : (poly n x).natDegree < r := by
  apply lt_of_le_of_lt _ (Nat.sub_lt hr (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem poly_coeff (n : ℕ) (x : Row r) (t : Fin r) :
    (poly n x).coeff t.val = (x t : ZMod n) := by
  unfold poly
  rw [finsetSum_coeff, sum_eq_single t, coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i _ hne
    rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr]
    exact fun h => (hne (Fin.ext h.symm)).elim
  · simp

theorem unique_row (hn : 2 ≤ n) (hr : 0 < r) (x y : Row r)
    (hx : ∀ i, x i < n) (hy : ∀ i, y i < n)
    (h : red n r (poly n x) = red n r (poly n y)) : x = y := by
  let : Fact (1 < n) := ⟨hn⟩
  have hd := AdjoinRoot.mk_eq_mk.mp h
  have eq : poly n x = poly n y := by
    by_contra bad
    have mon : (X ^ r - 1 : Polynomial (ZMod n)).Monic := by
      simpa only [map_one] using monic_X_pow_sub_C (1 : ZMod n) hr.ne'
    have l := mon.natDegree_le_of_dvd (sub_ne_zero.mpr bad) hd
    have e : (X ^ r - 1 : Polynomial (ZMod n)).natDegree = r := by
      simpa only [map_one] using natDegree_X_pow_sub_C (n := r) (1 : ZMod n)
    rw [e] at l
    exact (not_lt_of_ge l) ((natDegree_sub_le _ _).trans_lt
      (max_lt (poly_small n hr x) (poly_small n hr y)))
  funext i
  have c : (x i : ZMod n) = (y i : ZMod n) := by rw [← poly_coeff, ← poly_coeff, eq]
  have d := congrArg ZMod.val c
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hx i), Nat.mod_eq_of_lt (hy i)] at d

theorem lin_lt (hn : 0 < n) (a e : ℕ) (i : Fin r) : lin n r a e i < n := by
  rw [lin, save_eq]
  exact Nat.mod_lt _ hn

theorem power_lt (hn : 0 < n) (x : Row r) (m : ℕ) (i : Fin r) : power n x m i < n := by
  have h (u v : Row r) : conv n u v i < n := by
    rw [conv, save_eq]
    exact Nat.mod_lt _ hn
  induction m using Nat.binaryRec' with
  | zero => exact lin_lt hn _ _ _
  | bit b m hb _ =>
    rw [power, Nat.binaryRec_eq _ _ (.inr hb)]
    cases b <;> exact h _ _

/-- 递归值使用实体向量，以免在读取单个系数时重新构造前一层。 -/
def vecPow {r : ℕ} (n : ℕ) (x : Row r) : ℕ → Vector ℕ r :=
  Nat.binaryRec (motive := fun _ => Vector ℕ r) (Vector.ofFn (lin n r 0 0))
    (fun b _ y =>
      let s := Vector.ofFn (conv n y.get y.get)
      if b then Vector.ofFn (conv n s.get x) else s)

theorem vecPow_eq (n : ℕ) (x : Row r) (m : ℕ) :
    vecPow n x m = Vector.ofFn (power n x m) := by
  induction m using Nat.binaryRec' with
  | zero => rfl
  | bit b m h ih =>
    unfold vecPow power at *
    rw [Nat.binaryRec_eq _ _ (.inr h), Nat.binaryRec_eq _ _ (.inr h), ih]
    have aux (f : Row r) : (Vector.ofFn f).get = f := save_eq f
    simp only [aux]
    cases b <;> rfl

def check (n r a : ℕ) := decide (vecPow n (lin n r a 1) n = Vector.ofFn (lin n r a n))

theorem vec_eq (f g : Row r) : Vector.ofFn f = Vector.ofFn g ↔ f = g := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  funext i
  simpa using congrArg (fun v : Vector ℕ r => v.get i) h

theorem check_spec (hn : 2 ≤ n) (hr : 0 < r) (a : ℕ) :
    check n r a = true ↔ Congruence n r a := by
  have h0 : 0 < n := by omega
  rw [check, decide_eq_true_eq, vecPow_eq, vec_eq, Congruence, ← AdjoinRoot.mk_eq_mk]
  change _ ↔ red n r _ = red n r _
  have e : red n r (poly n (power n (lin n r a 1) n)) =
      red n r ((X - C (a : ZMod n)) ^ n) := by
    rw [red_power h0 hr, red_lin h0 hr, pow_one, map_pow]
  rw [← e, ← red_lin h0 hr]
  exact ⟨fun eq => by rw [eq], unique_row hn hr _ _ (power_lt h0 _ _) (lin_lt h0 _ _)⟩

end UniformPair
