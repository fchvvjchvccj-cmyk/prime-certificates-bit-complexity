import BitRace.Replay.GapProof
import BitRace.Replay.GapIndex

/-! A single determinant controls the cardinality of the generated
subgroup. No replacement row or separate square test is needed. -/
namespace BitRace.ShortSeeds.Gap
open BitRace.Offset.Ratio

variable {n T : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {x : Option I → ℕ} {E : I → Row I}

theorem contains (h : Valid n x E) (has : Include x T) :
    Has (image (relative h (dvd_refl n))) T := by
  have ref : unitAt h (dvd_refl n) none = 1 := by
    apply Units.ext
    simp only [unitAt,ZMod.coe_unitOfCoprime,has.1,Nat.cast_one,Units.val_one]
  intro t lo hi
  obtain ⟨j,eq⟩ := has.2 t (Finset.mem_Icc.mpr ⟨lo,hi⟩)
  cases j with
  | none =>
    rw [← eq,has.1,Nat.cast_one]
    exact ⟨1,Subgroup.one_mem _,Units.val_one⟩
  | some j =>
    exact ⟨_,label _ j,by rw [relative,ref,div_one,← eq];exact ZMod.coe_unitOfCoprime _ _⟩

theorem graph (hb : 2048 ≤ n.size) (h : Valid n x E) (has : Include x (cutoff n.size))
    (cert : (mat E).det.natAbs ∣ n-1) : n.Prime :=
  prime_of_subgroup hb _ (contains h has) ((order (reduce h (dvd_refl _))).trans cert)

def check (n T : ℕ) (x : Option I → ℕ) (E : I → Row I) :=
  decide (n.Coprime (∏ j, x j) ∧
    (∀ j, x (E j).a*x (E j).b ≡ x (E j).c*x (E j).e [MOD n]) ∧
    x none = 1 ∧ (∀ t ∈ Finset.Icc 1 T, ∃ j, x j = t) ∧
    (mat E).det.natAbs ∣ n-1)

theorem checked (hb : 2048 ≤ n.size) (ok : check n (cutoff n.size) x E = true) :
    n.Prime := by
  obtain ⟨prod,rows,one,all,div⟩ := of_decide_eq_true ok
  have h : Valid n x E :=
    ⟨fun j => ((Nat.coprime_prod_right_iff.mp prod) j (Finset.mem_univ _)).symm,rows⟩
  exact graph hb h ⟨one,all⟩ div

end BitRace.ShortSeeds.Gap



namespace BitRace.ShortSeeds.Gap

theorem root_bound {b : ℕ} (hb : 2048 ≤ b) : bits b ^ 2 < 2*b*(b.size+5) := by
  let k := slots b
  let d := b.size+5
  have dp : 0 < d := by unfold d;omega
  obtain ⟨six,_,_,fit,_⟩ := room hb
  change 6 ≤ k at six
  change bits b*k < b at fit
  have hi : b < (k+2)^2*d := by
    have eq : k+2 = (b/d).sqrt.succ := by unfold k slots d at *;omega
    apply (Nat.div_lt_iff_lt_mul dp).mp
    rw [eq]
    exact Nat.lt_succ_sqrt' _
  have step : b < 2*k^2*d := hi.trans_le (Nat.mul_le_mul_right _ (by nlinarith))
  apply Nat.lt_of_mul_lt_mul_right (a := k^2)
  calc
    _ = (bits b*k)^2 := (mul_pow _ _ _).symm
    _ ≤ b^2 := Nat.pow_le_pow_left fit.le 2
    _ < b*(2*k^2*d) := by rw [sq b];exact Nat.mul_lt_mul_of_pos_left step (by omega)
    _ = _ := by unfold d;ring

theorem subexponential {b t : ℕ} (hb : 2048 ≤ b) (bt : 16*t^4 ≤ b) :
    cutoff b ^ t < 2^b := by
  have r : 8 ≤ b.size := Nat.lt_size.mpr (by omega : 2^7 ≤ b)
  have step (u : ℕ) (h : 8 ≤ u) : u^2 ≤ 2^(u-1) := by
    induction u,h using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
      rw [show u+1-1 = (u-1)+1 by omega,pow_succ (2:ℕ)]
      nlinarith
  have sq := (step b.size r).trans (Nat.lt_size.mp (by omega : b.size-1 < b.size))
  have hi : 2*(b.size+5)*t^2 ≤ b := by
    apply le_of_not_gt
    intro no
    have le : (2*(b.size+5)*t^2)^2 ≤ b^2 := by
      calc
        _ ≤ (4*b.size*t^2)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = b.size^2*(16*t^4) := by ring
        _ ≤ _ := (Nat.mul_le_mul sq bt).trans_eq (pow_two _).symm
    exact le.not_gt (Nat.pow_lt_pow_left no (by decide))
  rw [cutoff,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  by_cases z : t = 0
  · rw [z,mul_zero];omega
  by_contra! bad
  have less := Nat.mul_lt_mul_of_pos_right (root_bound hb) (by positivity : 0 < t^2)
  have low := Nat.pow_le_pow_left bad 2
  rw [mul_pow] at low
  nlinarith only [less,low,Nat.mul_le_mul_left b hi]

end BitRace.ShortSeeds.Gap



/-! An order-free test of a relation graph and an unconditional
existence result for the indexed certificate. Both use the new bound. -/
namespace BitRace.ShortSeeds.Gap

open BitRace.Dispatch BitRace.Octant EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep
variable {n p K M : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {hk : 6 ≤ K} {f : Octant.Target K} (B : Trial e hk f M S)

def Found (n : ℕ) : Prop :=
  (∃ l, ∃ x : Table.Label n (cutoff n.size) l, Table.check n (cutoff n.size) l x = true) ∨
  (∃ m : ℕ, ∃ x : Option (Fin m) → ℕ, ∃ E : Fin m → Offset.Ratio.Row (Fin m),
    check n (cutoff n.size) x E = true)

theorem found_iff (hb : 2048 ≤ n.size) : n.Prime ↔ Found n := by
  refine ⟨fun hp => Or.inl ((table hb).mp hp),?_⟩
  rintro (t | ⟨_,_,_,pass⟩)
  · exact (table hb).mpr t
  · exact checked hb pass

def Implements := ∀ n z, reached K M n z → pick f n z = true →
  (B.yes n z = true → Found n) ∧ (high K n z → Found n → B.yes n z = true)

theorem bridge (large : 2048 ≤ M) (ok : Implements B) : ShortSeeds.Implements B := by
  intro n z hit picked
  have hb := large.trans hit.1
  rw [← ShortSeeds.found_iff hb,found_iff hb]
  exact ok n z hit picked

theorem frozen [Fintype S] {c : ℕ} (large : 16384 ≤ K) (big : 8*K ≤ M)
    (ok : Implements B) (time : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : D3.Frozen :=
  ShortSeeds.frozen B large big (bridge B (by omega) ok) time e3

end BitRace.ShortSeeds.Gap
