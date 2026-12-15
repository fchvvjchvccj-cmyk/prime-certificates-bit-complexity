import BitRace.Replay.OrderCoordinates
import BitRace.Replay.ColumnCheck

namespace BitRace.ShortSeeds.Coordinates
open BitRace.Relations BitRace.Offset.Ratio
variable {I : Type} [DecidableEq I] [Fintype I]
    {x : Option I → ℕ} {E : I → Row I} {j : I} {n F : ℕ} {c : I → ℕ}

def Detect (n F : ℕ) (x : Option I → ℕ) (E : I → Row I) (c : I → ℕ) :=
  ∀ p ∈ F.primeFactors, ∃ k, n.Coprime (x (some k)-1) ∧ (mat E).det.natAbs/p ∣ c k

theorem force (rows : Offset.Ratio.Valid n x E) (ref : x none = 1)
    (nz : (mat E).det ≠ 0) (one : c j = 1)
    (law : Aligned (mat E) (mat E).det.natAbs c)
    (part : F ∣ (mat E).det.natAbs) (hit : Detect n F x E c) :
    Fourth.Common n F := by
  intro q pr dv
  let : Fact q.Prime := ⟨pr⟩
  have rel := Offset.Ratio.reduce rows dv
  have order : F ∣ orderOf (relative rows dv j) := by
    refine Column.full_factor (Int.natAbs_pos.mpr nz) (order_divides rel j) part ?_
    intro p hp short
    obtain ⟨k,clean,see⟩ := hit p hp
    have fake := (coordinates rel nz one law k).symm.trans
      (orderOf_dvd_iff_pow_eq_one.mp (short.trans see))
    have eq : (x (some k):ZMod q) = 1 := by
      rw [← Column.project_value rows ref dv,fake,Units.val_one]
    have ge : 1 ≤ x (some k) := by
      by_contra! zero
      rw [show x (some k) = 0 by omega,Nat.cast_zero] at eq
      exact zero_ne_one eq
    apply pr.coprime_iff_not_dvd.mp (clean.of_dvd_left dv)
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub ge,Nat.cast_one,eq,sub_self]
  rw [← ZMod.card_units q]
  exact order.trans orderOf_dvd_card

theorem verify (hn : 2 ≤ n) (hb : 131072 ≤ n.size) (size : n ≤ F^4)
    (rows : Offset.Ratio.Valid n x E) (ref : x none = 1) (one : c j = 1)
    (law : Aligned (mat E) (mat E).det.natAbs c)
    (part : F ∣ (mat E).det.natAbs) (dvd : (mat E).det.natAbs ∣ n-1)
    (cover : Column.Covers x (EF.Criterion.Smooth.cutoff n.size)) (hit : Detect n F x E c) :
    n.Prime := by
  have nz : (mat E).det ≠ 0 := Int.natAbs_pos.mp (Nat.pos_of_dvd_of_pos dvd (by omega : 0 < n-1))
  let : NeZero n := ⟨by omega⟩
  apply Fourth.combine hn hb (force rows ref nz one law part hit) size
  have rel := Offset.Ratio.reduce rows (dvd_refl n)
  let g := relative rows (dvd_refl n) j
  have eq : g^(n-1) = 1 := orderOf_dvd_iff_pow_eq_one.mp ((order_divides rel j).trans dvd)
  refine ⟨g,by rw [← Units.val_pow_eq_pow_val,eq,Units.val_one],?_⟩
  intro p hp
  obtain ⟨k,hk⟩ := cover p hp
  have same : g ^ c k = relative rows (dvd_refl n) k := coordinates rel nz one law k
  exact ⟨c k,by rw [← Units.val_pow_eq_pow_val,same,Column.project_value rows ref,hk]⟩

def check (n F : ℕ) (x : Option I → ℕ) (E : I → Row I) (c : I → ℕ) (j : I) :=
  let D := (mat E).det.natAbs
  ((decide (2 ≤ n ∧ n ≤ F^4 ∧ F ∣ D ∧ D ∣ n-1 ∧ c j = 1 ∧
     x none = 1 ∧ n.Coprime (∏ k, x k)) &&
    decide (∀ t, x (E t).a*x (E t).b ≡ x (E t).c*x (E t).e [MOD n])) &&
   (decide (∀ k, c k < D) && decide (∀ t, linear D c (mat E t) = 0))) &&
  (decide (∀ p ∈ EF.Criterion.Smooth.pool (EF.Criterion.Smooth.cutoff n.size),
    ∃ k, x (some k) = p) &&
   decide (∀ p ∈ F.primeFactors, ∃ k, n.Coprime (x (some k)-1) ∧ D/p ∣ c k))

theorem sound (hb : 131072 ≤ n.size) (ok : check n F x E c j = true) : n.Prime := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hn,size,part,dv,one,ref,units⟩,rows⟩,_,law⟩,cover,hit⟩ := ok
  have valid : Offset.Ratio.Valid n x E :=
    ⟨fun k => ((Nat.coprime_prod_right_iff.mp units) k (Finset.mem_univ _)).symm,rows⟩
  exact verify hn hb size valid ref one law part dv cover hit

end BitRace.ShortSeeds.Coordinates
