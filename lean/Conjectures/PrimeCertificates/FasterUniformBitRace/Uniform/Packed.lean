import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Algorithm

namespace UniformPair

/-- 数组在寄存器中存为一个大整数，最低系数占最低的一组位。 -/
def pack (Q : ℕ) {r : ℕ} (x : Row r) := ∑ i, x i * Q ^ i.val

def unpack (Q r z : ℕ) : Row r := fun i => (z / Q^i.val) % Q

variable {Q r n : ℕ}

theorem pack_cons (Q : ℕ) (x : Row (r+1)) :
    pack Q x = x 0 + Q * pack Q (fun i : Fin r => x i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem pack_lt (x : Row r) (hx : ∀ i, x i < Q) :
    pack Q x < Q^r := by
  induction r with
  | zero => simp [pack]
  | succ r ih =>
    have h := ih (fun i => x i.succ) (fun i => hx i.succ)
    rw [pack_cons, pow_succ']
    have h1 := Nat.mul_le_mul_left Q h
    have h2 := hx 0
    nlinarith

theorem unpack_pack (x : Row r) (hx : ∀ i, x i < Q) : unpack Q r (pack Q x) = x := by
  induction r with
  | zero => funext i; exact Fin.elim0 i
  | succ r ih =>
    rw [pack_cons]
    have h0 := hx 0
    have hq : 0 < Q := by omega
    funext i
    cases i using Fin.cases with
    | zero => simp [unpack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      have hh := congrFun (ih (fun j => x j.succ) (fun j => hx j.succ)) i
      unfold unpack at *
      rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hq,
          Nat.div_eq_of_lt h0, zero_add]
      exact hh

def packedMul (n r Q x y : ℕ) :=
  pack Q (conv n (unpack Q r x) (unpack Q r y))

def packedPower (n r Q x : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) 1 (fun b _ y =>
    let s := packedMul n r Q y y
    if b then packedMul n r Q s x else s)

theorem pack_one (hn : 2 ≤ n) (hr : 0 < r) (Q : ℕ) :
    pack Q (lin n r 0 0) = 1 := by
  let z : Fin r := ⟨0,hr⟩
  unfold pack lin
  rw [save_eq, Finset.sum_eq_single z]
  · simp [z, Nat.mod_eq_of_lt (by omega : 1 < n)]
  · intro i _ h
    have ne : i.val ≠ 0 := fun eq => h (Fin.ext eq)
    simp [ne]
  · simp

theorem packedPower_eq (hn : 2 ≤ n) (hr : 0 < r) (hq : n ≤ Q) (x : Row r)
    (hx : ∀ i, x i < n) (m : ℕ) :
    packedPower n r Q (pack Q x) m = pack Q (power n x m) := by
  have h0 : 0 < n := by omega
  induction m using Nat.binaryRec' with
  | zero =>
    rw [packedPower, Nat.binaryRec_zero, power, Nat.binaryRec_zero, pack_one hn hr]
  | bit b m h ih =>
    have hy := unpack_pack (power n x m) (fun i => (power_lt h0 x m i).trans_le hq)
    have hs (y : Row r) : unpack Q r (pack Q (conv n y y)) = conv n y y := by
      apply unpack_pack
      intro i
      rw [conv, save_eq]
      exact (Nat.mod_lt _ h0).trans_le hq
    have hrx := unpack_pack x (fun i => (hx i).trans_le hq)
    unfold packedPower power at *
    rw [Nat.binaryRec_eq _ _ (.inr h), Nat.binaryRec_eq _ _ (.inr h), ih]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, packedMul, hy, hs, hrx]

def packedCheck (n r a : ℕ) : Bool :=
  let Q := 2^n.size
  decide (packedPower n r Q (pack Q (lin n r a 1)) n = pack Q (lin n r a n))

theorem packedCheck_eq (hn : 2 ≤ n) (hr : 0 < r) (a : ℕ) :
    packedCheck n r a = check n r a := by
  have h0 : 0 < n := by omega
  have hq : n ≤ 2^n.size := (Nat.size_le.mp le_rfl).le
  simp only [packedCheck, packedPower_eq hn hr hq _ (lin_lt h0 a 1), check, vecPow_eq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, vec_eq]
  constructor
  · intro he
    have hu := congrArg (unpack (2^n.size) r) he
    rwa [unpack_pack _ (fun i => (power_lt h0 _ _ i).trans_le hq),
      unpack_pack _ (fun i => (lin_lt h0 _ _ i).trans_le hq)] at hu
  · intro he
    rw [he]

end UniformPair
