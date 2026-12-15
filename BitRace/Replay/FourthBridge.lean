import BitRace.Replay.FourthScale
import BitRace.Replay.FourthLocal
import BitRace.Replay.FourthSemi

/-! Local projection data and a separate global seed graph. A square
graph only needs the seed primes, not every integer up to the limit. -/
namespace BitRace.ShortSeeds.Fourth

open BitRace.Relations BitRace.Offset.Ratio EF.Criterion.Smooth
variable {I : Type} [Fintype I] [DecidableEq I] {n F H : ℕ}
    {x : Option I → ℕ} {E : I → Row I} {i : I} {v : I → ℤ} {y : Diagram F}

def globalTest (n H : ℕ) (x : Option I → ℕ) (E : I → Row I) (i : I) (v : I → ℤ) : Bool :=
  decide (n.Coprime (∏ j, x j) ∧
    (∀ j, x (E j).a*x (E j).b ≡ x (E j).c*x (E j).e [MOD n]) ∧
    x none = 1 ∧ (∀ t ∈ EF.Criterion.Smooth.pool H, ∃ j, x (some j) = t) ∧
    (mat E).det.natAbs ∣ n-1 ∧
    (mat E).det.natAbs.Coprime ((mat E).updateRow i v).det.natAbs)

theorem global_certificate (hn : 2 ≤ n) (ok : globalTest n H x E i v = true) :
    ∃ g : ZMod n, g^(n-1) = 1 ∧ Generates g H := by
  obtain ⟨prod,rows,one,has,div,cop⟩ := of_decide_eq_true ok
  let : NeZero n := ⟨by omega⟩
  have valid : Offset.Ratio.Valid n x E :=
    ⟨fun j => ((Nat.coprime_prod_right_iff.mp prod) j (Finset.mem_univ _)).symm,rows⟩
  obtain ⟨g,hg,all⟩ := cyclic (Offset.Ratio.reduce valid (dvd_refl _))
    (show Pivot (mat E) i v from cop) div
  have ref : unitAt valid (dvd_refl n) none = 1 := by
    apply Units.ext
    simp only [unitAt,ZMod.coe_unitOfCoprime,one,Nat.cast_one,Units.val_one]
  refine ⟨g,by rw [← Units.val_pow_eq_pow_val,hg,Units.val_one],?_⟩
  intro p hp
  obtain ⟨j,hj⟩ := has p hp
  obtain ⟨k,h⟩ := all j
  refine ⟨k,?_⟩
  rw [← Units.val_pow_eq_pow_val,h,relative,ref,div_one,← hj]
  exact ZMod.coe_unitOfCoprime _ _

theorem combine (hn : 2 ≤ n) (hb : 131072 ≤ n.size)
    (cover : Common n F) (size : n ≤ F^4)
    (globalData : ∃ g : ZMod n, g^(n-1) = 1 ∧ Generates g (EF.Criterion.Smooth.cutoff n.size)) :
    n.Prime := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨g,eq,seed⟩ := globalData
  have order := Scale.high hn hb eq seed
  apply criterion (x := g.val) hn _ _ cover size
  · rwa [← EF.Criterion.power_one_iff,ZMod.natCast_zmod_val]
  · rwa [ZMod.natCast_zmod_val]

theorem by_graph (hb : 131072 ≤ n.size) (a : localTest n F y = true)
    (b : globalTest n (EF.Criterion.Smooth.cutoff n.size) x E i v = true) : n.Prime := by
  obtain ⟨hn,_,_,size,_⟩ := of_decide_eq_true a
  exact combine hn hb (common a) size (global_certificate hn b)

theorem by_table (hb : 131072 ≤ n.size) (a : localTest n F y = true)
    {l : ℕ → ℕ} {z : Table.Label n (EF.Criterion.Smooth.cutoff n.size) l}
    (b : Table.check n (EF.Criterion.Smooth.cutoff n.size) l z = true) : n.Prime := by
  obtain ⟨hn,_,_,size,_⟩ := of_decide_eq_true a
  obtain ⟨g,eq,seed⟩ := (Table.correct b).2.2
  exact combine hn hb (common a) size
    ⟨g,eq,fun p hp => seed p (mem_pool.mp hp).1.pos (mem_pool.mp hp).2⟩

def Pair (n F : ℕ) :=
  ∃ y : Diagram F, localTest n F y = true ∧
    ∃ l, ∃ z : Table.Label n (EF.Criterion.Smooth.cutoff n.size) l, Table.check n (EF.Criterion.Smooth.cutoff n.size) l z = true

theorem small (hb : 131072 ≤ n.size) : EF.Criterion.Smooth.cutoff n.size < n := by
  have step (b : ℕ) (lo : 16 ≤ b) : b^2 < 2^(b-1) := by
    induction b,lo using Nat.le_induction with
    | base => decide
    | succ b hb ih =>
      rw [show b+1-1 = b-1+1 by omega,pow_succ (2:ℕ)]
      nlinarith
  exact lt_of_le_of_lt (Nat.div_le_self _ _)
    ((step n.size (by omega)).trans_le (Nat.lt_size.mp (by omega)))

theorem available (hb : 131072 ≤ n.size) (le : 3 ≤ F)
    (size : n ≤ F^4) (div : F ∣ n-1) : n.Prime ↔ Pair n F := by
  constructor
  · intro hp
    obtain ⟨y,h⟩ := local_witness hp le size div
    exact ⟨y,h,Table.exists_table hp (small hb)⟩
  · rintro ⟨_,a,_,_,b⟩
    exact by_table hb a b

end BitRace.ShortSeeds.Fourth
