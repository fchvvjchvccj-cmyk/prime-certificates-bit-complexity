import BitRace.Replay.SeedCore
import BitRace.Replay.SeedPivot

/-! A local-product check of the short-seed condition. Two integer
determinants and their gcd suffice for simultaneity. The supplied
labels may include auxiliaries outside the small interval. -/
namespace BitRace.ShortSeeds
open BitRace.Offset.Ratio
variable {I : Type} [Fintype I] [DecidableEq I]
    {n T : ℕ} {x : Option I → ℕ} {E : I → Row I} {i : I} {v : I → ℤ}

def Include (x : Option I → ℕ) (T : ℕ) :=
  x none = 1 ∧ ∀ t ∈ Finset.Icc 1 T, ∃ j, x j = t

theorem rich (hn : 1 < n) (valid : Valid n x E)
    (has : Include x T) (small : (mat E).det.natAbs ∣ n-1)
    (minor : Pivot (mat E) i v) : Rich n T := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨g,hg,all⟩ := cyclic (reduce valid (dvd_refl _)) minor small
  have ref : unitAt valid (dvd_refl n) none = 1 := by
    apply Units.ext
    simp only [unitAt,ZMod.coe_unitOfCoprime,has.1,Nat.cast_one,Units.val_one]
  refine ⟨g,by rw [← Units.val_pow_eq_pow_val,hg,Units.val_one],?_⟩
  intro t lo hi
  obtain ⟨j,eq⟩ := has.2 t (Finset.mem_Icc.mpr ⟨lo,hi⟩)
  cases j with
  | none =>
    rw [← eq,has.1,Nat.cast_one]
    exact ⟨0,pow_zero _⟩
  | some j =>
    obtain ⟨k,h⟩ := all j
    refine ⟨k,?_⟩
    rw [← Units.val_pow_eq_pow_val,h,relative,ref,div_one,← eq]
    exact ZMod.coe_unitOfCoprime _ _

def test (n T : ℕ) (x : Option I → ℕ) (E : I → Row I) (i : I) (v : I → ℤ) : Bool :=
  decide (1 < n ∧ n.sqrt^2 ≠ n ∧ n.Coprime (∏ j, x j) ∧
    (∀ j, x (E j).a*x (E j).b ≡ x (E j).c*x (E j).e [MOD n]) ∧
    x none = 1 ∧ (∀ t ∈ Finset.Icc 1 T, ∃ j, x j = t) ∧
    (mat E).det.natAbs ∣ n-1 ∧
    (mat E).det.natAbs.Coprime ((mat E).updateRow i v).det.natAbs)

theorem packet (ok : test n T x E i v = true) : 1 < n ∧ n.sqrt^2 ≠ n ∧ Rich n T := by
  obtain ⟨hn,ns,prod,rows,one,all,div,cop⟩ := of_decide_eq_true ok
  have valid : Valid n x E :=
    ⟨fun j => ((Nat.coprime_prod_right_iff.mp prod) j (Finset.mem_univ _)).symm,rows⟩
  exact ⟨hn,ns,rich hn valid ⟨one,all⟩ div (i := i) (v := v) cop⟩

theorem verified (hb : 2048 ≤ n.size) (ok : test n (limit n.size) x E i v = true) :
    n.Prime := (criterion hb).mpr (packet ok).2

omit [DecidableEq I] in
theorem count (has : Include x T) : T ≤ Fintype.card I+1 := by
  have sub : Finset.Icc 1 T ⊆ Finset.univ.image x := by
    intro t h
    obtain ⟨j,hj⟩ := has.2 t h
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  have le := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa only [Nat.card_Icc,Nat.add_sub_cancel,Finset.card_univ,Fintype.card_option] using le

end BitRace.ShortSeeds
