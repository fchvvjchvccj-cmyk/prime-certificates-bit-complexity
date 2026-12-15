import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Sums
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Packed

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

theorem binMul (hn : Bin B G n) (hr : Unary B G r) (hq : Bin B G Q)
    (hx : Bin B G x) (hy : Bin B G y) :
    Bin B G (fun i => packedMul (n i) (r i) (Q i) (x i) (y i)) := by
  unfold packedMul
  apply binPack hr hq
  intro J e H k ext t
  simp only [conv, save_eq]
  apply Bin.mod _ (ext.bin hn)
  apply sumFin (ext.un hr)
  intro K e' H' i ext' u
  have xi := binUnpack (r := fun p => r (e (e' p)))
    (ext'.bin (ext.bin hq)) (ext'.bin (ext.bin hx)) i u
  apply sumFin (ext'.un (ext.un hr))
  intro L e'' H'' j ext'' v
  have yj := binUnpack (r := fun p => r (e (e' (e'' p))))
    (ext''.bin (ext'.bin (ext.bin hq))) (ext''.bin (ext'.bin (ext.bin hy))) j v
  have rr := ext''.bin (ext'.bin (ext.bin hr.bin))
  have tt := ext''.bin (ext'.bin t.bin)
  have idx := ((ext''.bin u.bin).add v.bin).mod rr
  apply ((tt.equal idx).choose ((ext''.bin xi).mul yj) (Bin.const 0)).congr
  intro p
  simp only [decide_eq_true_eq]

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
    (lo : ∀ i, 2 ≤ n i) (pos : ∀ i, 0 < r i) :
    Bin B G (fun i => packedPower (n i) (r i) (2^(n i).size)
      (pack (2^(n i).size) (lin (n i) (r i) (a i) 1)) (n i)) := by
  have hq := binBase hn
  have hx := binLin hn hr hq ha (Bin.const 1)
  apply binaryLoop hn (fun i z => packedPower (n i) (r i) (2^(n i).size)
    (pack (2^(n i).size) (lin (n i) (r i) (a i) 1)) z) (Bin.const 1)
    (hn.bound.mul hr.bound)
  · intro i z _
    have h2 := lo i
    have h0 : 0 < n i := by omega
    have hu : n i ≤ 2^(n i).size := (Nat.size_le.mp le_rfl).le
    rw [packedPower_eq h2 (pos i) hu _ (lin_lt h0 _ _)]
    apply Nat.size_le.mpr
    rw [pow_mul]
    exact pack_lt _ (fun t => (power_lt h0 _ _ t).trans_le hu)
  · intro J e H z ext hz _ curr old
    have v := binMul (ext.bin hn) (ext.un hr) (ext.bin hq) old old
    have w := binMul (ext.bin hn) (ext.un hr) (ext.bin hq) v (ext.bin hx)
    apply (curr.odd.choose w v).congr
    intro j
    exact (pow_step _ _ _ _ _ (hz j)).symm

theorem binCheck (hn : Bin B G n) (hr : Unary B G r) (ha : Bin B G a)
    (lo : ∀ i, 2 ≤ n i) (pos : ∀ i, 0 < r i) :
    Bit B G (fun i => packedCheck (n i) (r i) (a i)) :=
  (binPower hn hr ha lo pos).equal (binLin hn hr (binBase hn) ha hn)

end UniformPair.Flow
