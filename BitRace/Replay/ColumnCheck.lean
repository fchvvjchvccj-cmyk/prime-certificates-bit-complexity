import BitRace.Replay.OrderColumn

namespace BitRace.ShortSeeds.Column
open BitRace.Relations BitRace.Offset.Ratio
variable {I : Type} [DecidableEq I] [Fintype I]
    {x : Option I → ℕ} {E : I → Row I} {i j : I} {n q F : ℕ}

def Covers (x : Option I → ℕ) (H : ℕ) :=
  ∀ p ∈ EF.Criterion.Smooth.pool H, ∃ k : I, x (some k) = p

def Detect (n F : ℕ) (x : Option I → ℕ) (E : I → Row I) (i : I) :=
  ∀ p ∈ F.primeFactors, ∃ k : I,
    n.Coprime (x (some k)-1) ∧ (mat E).det.natAbs/p ∣
      ((mat E).adjugate k i).natAbs

omit [DecidableEq I] [Fintype I] in
theorem project_value (rows : Offset.Ratio.Valid n x E) (one : x none = 1)
    (dv : q ∣ n) (k : I) :
    (relative rows dv k : ZMod q) = x (some k) := by
  have ref : unitAt rows dv none = 1 := by
    apply Units.ext
    simp only [unitAt,ZMod.coe_unitOfCoprime,one,Nat.cast_one,Units.val_one]
  rw [relative,ref,div_one]
  exact ZMod.coe_unitOfCoprime _ _

theorem force (rows : Offset.Ratio.Valid n x E) (one : x none = 1)
    (nz : 0 < (mat E).det.natAbs) (pivot : Pivot (mat E) i (basis j))
    (part : F ∣ (mat E).det.natAbs) (hit : Detect n F x E i) :
    Fourth.Common n F := by
  intro q pr dv
  let : Fact q.Prime := ⟨pr⟩
  have rel := Offset.Ratio.reduce rows dv
  have order : F ∣ orderOf (relative rows dv j) := by
    refine full_factor nz (order_divides rel j) part ?_
    intro p hp
    obtain ⟨k,clean,see⟩ := hit p hp
    apply survives rel pivot (k := k) _ (by rw [same_column];exact see)
    intro fake
    have eq : (x (some k):ZMod q) = 1 := by rw [← project_value rows one dv,fake,Units.val_one]
    have ge : 1 ≤ x (some k) := by
      by_contra! zero
      rw [show x (some k) = 0 by omega,Nat.cast_zero] at eq
      exact zero_ne_one eq
    apply pr.coprime_iff_not_dvd.mp (clean.of_dvd_left dv)
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub ge,Nat.cast_one,eq,sub_self]
  rw [← ZMod.card_units q]
  exact order.trans orderOf_dvd_card

theorem global_size (hn : 2 ≤ n) (hb : 131072 ≤ n.size)
    (rows : Offset.Ratio.Valid n x E) (one : x none = 1)
    (pivot : Pivot (mat E) i (basis j)) (dvd : (mat E).det.natAbs ∣ n-1)
    (cover : Covers x (EF.Criterion.Smooth.cutoff n.size)) :
    ∃ g : ZMod n, g^(n-1) = 1 ∧ n < orderOf g ^ 2 := by
  let : NeZero n := ⟨by omega⟩
  have rel := Offset.Ratio.reduce rows (dvd_refl n)
  let g := relative rows (dvd_refl n) j
  have eq : g^(n-1) = 1 := orderOf_dvd_iff_pow_eq_one.mp ((order_divides rel j).trans dvd)
  have law : (g:ZMod n)^(n-1) = 1 := by rw [← Units.val_pow_eq_pow_val,eq,Units.val_one]
  refine ⟨g,law,Fourth.Scale.high hn hb law ?_⟩
  intro p hp
  obtain ⟨k,hk⟩ := cover p hp
  obtain ⟨a,ha⟩ := generates rel pivot k
  exact ⟨a,by rw [← Units.val_pow_eq_pow_val,show g^a = _ from ha,
    project_value rows one,hk]⟩

def check (n F : ℕ) (x : Option I → ℕ) (E : I → Row I) (i j : I) :=
  let D := (mat E).det.natAbs
  let C := (mat E).adjugate
  ((decide (2 ≤ n ∧ n ≤ F^4 ∧ F ∣ D ∧ D ∣ n-1 ∧ D.Coprime (C j i).natAbs ∧
    x none = 1 ∧ n.Coprime (∏ k, x k)) &&
  decide (∀ t, x (E t).a*x (E t).b ≡ x (E t).c*x (E t).e [MOD n])) &&
  decide (∀ p ∈ EF.Criterion.Smooth.pool (EF.Criterion.Smooth.cutoff n.size),
    ∃ k, x (some k) = p)) &&
  decide (∀ p ∈ F.primeFactors, ∃ k, n.Coprime (x (some k)-1) ∧ D/p ∣ (C k i).natAbs)

theorem sound (hb : 131072 ≤ n.size) (ok : check n F x E i j = true) : n.Prime := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hn,sz,part,dv,cop,one,units⟩,rows⟩,seeds⟩,detection⟩ := ok
  have valid : Offset.Ratio.Valid n x E :=
    ⟨fun k => ((Nat.coprime_prod_right_iff.mp units) k (Finset.mem_univ _)).symm,rows⟩
  have pivot : Pivot (mat E) i (basis j) := by
    change (mat E).det.natAbs.Coprime (swapRow (mat E) i j).det.natAbs
    rwa [row_value]
  have nz := Nat.pos_of_dvd_of_pos dv (by omega : 0 < n-1)
  have common := force valid one nz pivot part detection
  obtain ⟨g,eq,large⟩ := global_size hn hb valid one pivot dv seeds
  let : NeZero n := ⟨by omega⟩
  apply Fourth.criterion (x := g.val) hn _ _ common sz
  · rwa [← EF.Criterion.power_one_iff,ZMod.natCast_zmod_val]
  · rwa [ZMod.natCast_zmod_val]

end BitRace.ShortSeeds.Column
