import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Sums
import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Packed
import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.SparseRow

namespace UniformPair.Flow

variable {I : Type} {B : I → ℕ} {G : I → Store} {n r Q x y a z : I → ℕ}

/-- 用有限和对系数行作定长打包。 -/
theorem binPack (u : Unary B G r) (q : Bin B G Q) (F : (i : I) → Row (r i))
    (coeff : ∀ {J : Type} (e : J → I) (H : J → Store) (k : (j : J) → Fin (r (e j))),
      Extends B G e H → Unary (fun j => B (e j)) H (fun j => (k j).val) →
      Bin (fun j => B (e j)) H (fun j => F (e j) (k j))) :
    Bin B G (fun i => pack (Q i) (F i)) := by
  apply sumFin u (fun i j => F i j * Q i ^ j.val)
  intro J e H k ext h
  exact (coeff e H k ext h).mul ((ext.bin q).pow h)

theorem binLin (hn : Bin B G n) (hr : Unary B G r) (hq : Bin B G Q)
    (ha : Bin B G a) (hz : Bin B G z) :
    Bin B G (fun i => pack (Q i) (lin (n i) (r i) (a i) (z i))) := by
  apply binPack hr hq
  intro J e H k ext t
  have m := ext.bin hn
  have p := (t.bin.equal ((ext.bin hz).mod (ext.bin hr.bin))).choose (Bin.const 1) (Bin.const 0)
  have v := t.bin.zero.choose (m.sub ((ext.bin ha).mod m)) (Bin.const 0)
  apply ((p.add v).mod m).congr
  intro j
  simp only [lin, save_eq, decide_eq_true_eq]

theorem binUnpack (hq : Bin B G Q) (hx : Bin B G x)
    (idx : (i : I) → Fin (r i)) (hk : Unary B G (fun i => (idx i).val)) :
    Bin B G (fun i => unpack (Q i) (r i) (x i) (idx i)) :=
  (hx.div (hq.pow hk)).mod hq

/-- 用两段不回绕的区间计算循环下标，避免再枚举右下标。 -/
theorem unaryIndex (hr : Unary B G r) (t i : (j : I) → Fin (r j))
    (ht : Unary B G (fun j => (t j).val)) (hi : Unary B G (fun j => (i j).val)) :
    Unary B G (fun j => (t j - i j).val) := by
  apply (Can.ite (hi.bin.le ht.bin) (ht.sub hi) ((hr.sub hi).add ht)).eq
  intro j
  simp only [Fin.val_sub,decide_eq_true_eq]
  have lt := (i j).isLt
  have lu := (t j).isLt
  split
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    congr 1
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem binSquare (hn : Bin B G n) (hr : Unary B G r) (hq : Bin B G Q)
    (hx : Bin B G x) :
    Bin B G (fun i => packedMul (n i) (r i) (Q i) (x i) (x i)) := by
  simp only [packedMul,← Single.square_eq]
  apply binPack hr hq
  intro J e H k ext t
  simp only [Single.square_sum]
  apply Bin.mod _ (ext.bin hn)
  apply sumFin (ext.un hr)
  intro K g L i lift' u
  let j := fun p => k (g p) - i p
  have v := unaryIndex (lift'.un (ext.un hr)) (fun p => k (g p)) i (lift'.un t) u
  have get := fun (a : (p : K) → Fin (r (e (g p)))) =>
    binUnpack (r := fun p => r (e (g p)))
      (lift'.bin (ext.bin hq)) (lift'.bin (ext.bin hx)) a
  have prod := (get i u).mul (get j v)
  have term := (u.bin.equal v.bin).choose prod prod.double
  apply ((u.bin.le v.bin).choose term (Bin.const 0)).congr
  intro p
  simp only [Single.paired,decide_eq_true_eq,Fin.le_def,Fin.val_inj,two_mul,j]

theorem binTwist (hn : Bin B G n) (hr : Unary B G r) (ha : Bin B G a)
    (hq : Bin B G Q) (hx : Bin B G x) (lo : ∀ i, 2 ≤ n i)
    (pos : ∀ i, 1 < r i) (le : ∀ i, n i ≤ Q i) :
    Bin B G (fun i => packedMul (n i) (r i) (Q i) (x i)
      (pack (Q i) (lin (n i) (r i) (a i) 1))) := by
  have reduce (i : I) :
      unpack (Q i) (r i) (pack (Q i) (lin (n i) (r i) (a i) 1)) =
        lin (n i) (r i) (a i) 1 :=
    unpack_pack _ (fun t => (lin_lt (by have := lo i; omega) _ _ t).trans_le (le i))
  simp only [packedMul, reduce, ← Single.twist_eq (lo _) (pos _)]
  apply binPack hr hq
  intro J e H k ext t
  let one : (j : J) → Fin (r (e j)) := fun j =>
    ⟨1 % r (e j), Nat.mod_lt _ (by have := pos (e j); omega)⟩
  have oneVal : Unary (fun j => B (e j)) H (fun j => (one j).val) :=
    (Unary.const 1).congr (by intro j; exact (Nat.mod_eq_of_lt (pos (e j))).symm)
  have prev := unaryIndex (ext.un hr) k one t oneVal
  have get := fun (i : (j : J) → Fin (r (e j))) =>
    binUnpack (r := fun j => r (e j)) (ext.bin hq) (ext.bin hx) i
  have m := ext.bin hn
  have c := (m.sub ((ext.bin ha).mod m)).mod m
  exact ((get (fun j => k j - one j) prev).add ((get k t).mul c)).mod m

theorem binBase (hn : Bin B G n) : Bin B G (fun i => 2^(n i).size) :=
  (Bin.const 2).pow hn.len

theorem pow_step (n r Q x z : ℕ) (hz : 0 < z) :
    packedPower n r Q x z =
      let y := packedPower n r Q x (z / 2)
      let v := packedMul n r Q y y
      if z.bodd then packedMul n r Q v x else v := by
  induction z using Nat.binaryRec' with
  | zero => omega
  | bit b m h ih =>
    rw [← Nat.div2_val, Nat.div2_bit, Nat.bodd_bit]
    unfold packedPower
    rw [Nat.binaryRec_eq _ _ (.inr h)]

theorem binPower (hn : Bin B G n) (hr : Unary B G r) (ha : Bin B G a)
    (lo : ∀ i, 2 ≤ n i) (pos : ∀ i, 1 < r i) :
    Bin B G (fun i => packedPower (n i) (r i) (2^(n i).size)
      (pack (2^(n i).size) (lin (n i) (r i) (a i) 1)) (n i)) := by
  have hq := binBase hn
  apply binaryLoop hn (fun i z => packedPower (n i) (r i) (2^(n i).size)
    (pack (2^(n i).size) (lin (n i) (r i) (a i) 1)) z) (Bin.const 1)
    (hn.bound.mul hr.bound)
  · intro i z _
    have h2 := lo i
    have h0 : 0 < n i := by omega
    have hu : n i ≤ 2^(n i).size := (Nat.size_le.mp le_rfl).le
    rw [packedPower_eq h2 (lt_trans (by decide : 0 < 1) (pos i)) hu _ (lin_lt h0 _ _)]
    apply Nat.size_le.mpr
    rw [pow_mul]
    exact pack_lt _ (fun t => (power_lt h0 _ _ t).trans_le hu)
  · intro J e H z ext hz _ curr old
    have v := binSquare (ext.bin hn) (ext.un hr) (ext.bin hq) old
    have w := binTwist (ext.bin hn) (ext.un hr) (ext.bin ha) (ext.bin hq) v
      (fun j => lo _) (fun j => pos _) (fun j => (Nat.size_le.mp le_rfl).le)
    apply (curr.odd.choose w v).congr
    intro j
    exact (pow_step _ _ _ _ _ (hz j)).symm

theorem binCheck (hn : Bin B G n) (hr : Unary B G r) (ha : Bin B G a)
    (lo : ∀ i, 2 ≤ n i) (pos : ∀ i, 1 < r i) :
    Bit B G (fun i => packedCheck (n i) (r i) (a i)) :=
  (binPower hn hr ha lo pos).equal (binLin hn hr (binBase hn) ha hn)

end UniformPair.Flow
