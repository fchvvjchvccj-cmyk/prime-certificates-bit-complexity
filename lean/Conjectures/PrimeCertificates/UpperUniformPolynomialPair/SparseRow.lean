import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.DirectRow

namespace UniformPair.Single

open Finset

variable {n r : ℕ}

/-- 卷积平方只乘一次无序对。对角线上只取一份，其他项用加法翻倍。 -/
def paired (x : Row r) (i j : Fin r) : ℕ :=
  if i ≤ j then
    let v := x i * x j
    if i = j then v else v + v
  else 0

theorem paired_sum (x : Row r) (i j : Fin r) :
    paired x i j + paired x j i = x i * x j + x j * x i := by
  rcases lt_trichotomy i j with lt|eq|gt
  · simp [paired,lt.le,lt.not_ge,lt.ne,mul_comm]
  · simp [eq,paired]
  · simp [paired,gt.le,gt.not_ge,gt.ne,mul_comm]

/-- 用倒序尾递归累加，避免为每个输出系数构造一份下标列表。 -/
def accumulate (x : Row r) (t : Fin r) : (i : ℕ) → i ≤ r → ℕ → ℕ
  | 0, _, s => s
  | i+1, h, s =>
    let j : Fin r := ⟨i,h⟩
    accumulate x t i (Nat.le_of_succ_le h) (s + paired x j (t-j))

theorem accumulate_eq (x : Row r) (t : Fin r) (i : ℕ) (hi : i ≤ r) (s : ℕ) :
    accumulate x t i hi s =
      s + ∑ j ∈ range i, if h : j < r then paired x ⟨j,h⟩ (t-⟨j,h⟩) else 0 := by
  induction i generalizing s with
  | zero => simp [accumulate]
  | succ i ih =>
    rw [accumulate,ih,sum_range_succ,dite_eq_left (show i < r from hi)]
    ac_rfl

def square (n : ℕ) (x : Row r) : Row r :=
  fun t => accumulate x t r le_rfl 0 % n

theorem square_sum (n : ℕ) (x : Row r) (t : Fin r) :
    square n x t = (∑ i : Fin r, paired x i (t-i)) % n := by
  rw [square,accumulate_eq,zero_add,Finset.sum_fin_eq_sum_range]

theorem square_eq (n : ℕ) (x : Row r) : square n x = conv n x x := by
  rw [← Reduced.mulRow_eq]
  funext t
  let : NeZero r := ⟨by have := t.isLt; omega⟩
  simp only [square_sum,Reduced.mulRow,save_eq]
  congr 1
  have flip (f : Fin r → Fin r → ℕ) :
      (∑ i, f (t-i) i) = ∑ i, f i (t-i) := by
    simpa only [Equiv.subLeft_apply, sub_sub_cancel] using
      (Equiv.subLeft t).sum_comp (fun i => f i (t-i))
  have total := sum_congr (s₁ := univ) rfl (fun i _ => paired_sum x i (t-i))
  rw [sum_add_distrib, sum_add_distrib, flip (paired x), flip (fun i j => x i * x j)] at total
  omega

/-- 与 X-a 相乘只访问前一项和本项，使用自然数的非负代表。 -/
def twist (n a : ℕ) (x : Row r) : Row r :=
  let c := (n - a % n) % n
  fun t =>
    let one : Fin r := ⟨1 % r,Nat.mod_lt _ (by have := t.isLt; omega)⟩
    (x (t-one) + x t * c) % n

theorem twist_eq (hn : 2 ≤ n) (hr : 1 < r) (a : ℕ) (x : Row r) :
    twist n a x = conv n x (lin n r a 1) := by
  rw [← Reduced.mulRow_eq]
  let : NeZero r := ⟨by omega⟩
  let u : Fin r := ⟨1 % r,Nat.mod_lt _ (by omega)⟩
  let c := (n - a % n) % n
  have lin_eq (i : Fin r) :
      lin n r a 1 i = (if i = u then 1 else 0) + (if i = 0 then c else 0) := by
    have ne : u ≠ 0 := by
      intro e
      have h : 1 % r = 0 := congrArg Fin.val e
      rw [Nat.mod_eq_of_lt hr] at h
      omega
    have hv : i.val = 1 % r ↔ i = u := @Fin.val_inj r i u
    have hz : i.val = 0 ↔ i = 0 := @Fin.val_inj r i 0
    simp only [lin,save_eq,hv,hz]
    by_cases h : i = u
    · simp [h,ne,Nat.mod_eq_of_lt (show 1 < n by omega)]
    · by_cases z : i = 0 <;> simp [h,z,c,Ne.symm ne]
  funext t
  have sub (i j : Fin r) : t-i = j ↔ i = t-j := by
    constructor
    · intro h
      rw [← h, sub_sub_cancel]
    · intro h
      rw [h, sub_sub_cancel]
  simp only [twist,save_eq,Reduced.mulRow,lin_eq,sub,sub_zero,mul_add,mul_ite,mul_one,
    mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rfl

/-- 直接填充向量。若在逐项求值的函数内部先保存整行，每项都会重新构造向量。 -/
def line (n r a e : ℕ) : Vector ℕ r := Vector.ofFn fun t =>
  ((if t.val = (e % r) then 1 else 0) +
    (if t.val = 0 then n - (a % n) else 0)) % n

theorem line_eq (n r a e : ℕ) : line n r a e = Vector.ofFn (lin n r a e) := by
  rw [lin,save_eq]
  rfl

/-- 各位仅做一次平方，置位时再做一次线性移位。 -/
def fastPow (n r a : ℕ) : ℕ → Vector ℕ r :=
  Nat.binaryRec (motive := fun _ => Vector ℕ r) (line n r 0 0)
    (fun b _ y =>
      let s := Vector.ofFn (square n y.get)
      if b then Vector.ofFn (twist n a s.get) else s)

theorem fastPow_eq (hn : 2 ≤ n) (hr : 1 < r) (a m : ℕ) :
    fastPow n r a m = vecPow n (lin n r a 1) m := by
  simp only [fastPow,vecPow,line_eq,square_eq,twist_eq hn hr]

def check (n r a : ℕ) := decide (fastPow n r a n = line n r a n)

theorem check_spec (hn : 2 ≤ n) (hr : 1 < r) (a : ℕ) :
    check n r a = true ↔ Congruence n r a := by
  rw [check,fastPow_eq hn hr,line_eq]
  exact UniformPair.check_spec hn (by omega) a

end UniformPair.Single
