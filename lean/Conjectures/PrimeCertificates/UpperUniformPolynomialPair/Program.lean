import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Bounds
import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Sums

namespace UniformPair.Flow

open Single

variable {I : Type} {B : I → ℕ} {G : I → Store} {n r lo t : I → ℕ}

/-- 双栈机只需实现与共享幂筛选相同的布尔函数。这里用有界循环检查其规格，
不假定栈上有常数时间的哈希操作。 -/
theorem bitShared (a : Bin B G n) (u : Unary B G r) :
    Bit B G (fun i => shared (n i) (r i) (n i).size) := by
  let P := fun i k => ¬ (n i)^(k+1) ≡ 1 [MOD r i]
  have test := every (a.len.mul a.len) P (by
    intro J e H k ext _ j
    have modulus := ext.bin u.bin
    have x := ((ext.bin a).pow (j.add (Unary.const 1))).mod modulus
    refine ⟨_,(x.equal ((Bin.const 1).mod modulus)).not,fun i => ?_⟩
    simp [P,Nat.ModEq])
  obtain ⟨b,hb,h⟩ := test
  apply hb.eqv
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [h,shared_spec,Long,sq]

/-- 从右端点向左更新第一个合格模数，逐轮保存一个不超过右端点的计数器。 -/
theorem unarySeek (a : Bin B G n) (start : Unary B G lo) (total : Unary B G t) :
    Unary B G (fun i => seek (n i) (n i).size (t i) (lo i)) := by
  let F := fun i k => marks (seek (n i) (n i).size (t i-k) (lo i+k))
  have init : Can B G (fun i => F i (t i)) :=
    (start.add total).eq (by intro i; simp [F,seek])
  have result := down (F := F) total init (start.bound.add total.bound) (by
    intro i k hk
    unfold F
    rw [marklen]
    have le := (seek_spec (n i) (n i).size (t i-k) (lo i+k)).2.1
    omega) (by
      intro J e H k ext lt count old
      have now := (ext.un start).add count
      apply (Can.ite (bitShared (ext.bin a) now) now old).eq
      intro j
      dsimp only [F]
      rw [show t (e j)-k j = t (e j)-(k j+1)+1 by have := lt j; omega,seek]
      rw [show lo (e j)+(k j+1) = lo (e j)+k j+1 by omega]
      split <;> rfl)
  exact result.eq (by intro i; simp [F])

theorem unarySelect (a : Bin B G n) :
    Unary B G (fun i => Single.select (n i)) := by
  have w := a.len.mul a.len
  have start := w.add (Unary.const 1)
  have cap := ((a.len.mul w).mul start).add (Unary.const 6)
  apply (unarySeek a start (cap.sub start)).congr
  intro i
  simp only [Single.select,Single.cap,sq]

/-- 只对多项式有界的模数取一元整数平方根。 -/
theorem unarySqrt (u : Unary B G r) : Unary B G (fun i => (r i).sqrt) := by
  let F := fun i k => marks ((r i).sqrt-k)
  have init : Can B G (fun i => F i (r i)) := (Can.const []).eq
    (by intro i; simp [F,Nat.sub_eq_zero_of_le (Nat.sqrt_le_self _),marks])
  have result := down (F := F) u init u.bound
    (fun i k _ => (marklen _).le.trans ((Nat.sub_le _ _).trans (Nat.sqrt_le_self _))) (by
      intro J e H k ext _ count old
      have s := count.add (Unary.const 1)
      have cmp := (s.mul s).bin.le (ext.bin u.bin)
      apply (Can.ite cmp (old.push false) old).eq
      intro j
      dsimp only [F]
      simp only [decide_eq_true_eq,← Nat.le_sqrt]
      split
      · unfold marks
        rw [show (r (e j)).sqrt-k j = (r (e j)).sqrt-(k j+1)+1 by omega, List.replicate_succ]
      · rw [show (r (e j)).sqrt-k j = (r (e j)).sqrt-(k j+1) by omega])
  exact result.eq (by intro i; simp [F])

end UniformPair.Flow
