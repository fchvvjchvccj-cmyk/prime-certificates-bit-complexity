import BitRace.Replay.BriefTransfer
import BitRace.Replay.LogBalance

/-! A positive constant success rate on the actual short-word
sampler, counting overwritten bits and all rejected leaves. -/
namespace BitRace.Brief.Fraction
open Replay Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep

variable {C K M p b : ℕ} {A S : Type} {F : Focus.Rewrite K}
  {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K} {P : Plan A}
  {T : Engine e d F M (Sample.width C) S}

def Charge (T : Engine e d F M (Sample.width C) S) (p : ℕ) :=
  ∀ z, live F M (Sample.width C) p z →
    T.steps p (F.word p z) ≤ if T.yes p (F.word p z) then 11*p.size^2/20 else p.size^2/512

theorem room (hc : C ≤ 32) (hk : 16384 ≤ K) (hb : 8*K ≤ b) :
    let H := Sample.generated C K b
    H + 11*b^2/20 + 9*(H+b^2/512) < CM.V b := by
  have pre := (Sample.saved hc hk hb).2
  have vs := CM.two_sq_lt_three_V (show 2048 ≤ b by omega)
  dsimp only
  omega

theorem due (hc : C ≤ 32) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (big : M ≤ p.size)
    (price : Charge T p) : T.Due (Sample.fee C) p 0 := by
  intro z hit
  have h := price z hit
  have bnd := room hc hk (hm.trans big)
  dsimp only [Sample.generated,Sample.common] at bnd
  have w := (Sample.lengths hc p.size).1
  split at h <;> omega

theorem tenth (hc : C ≤ 32) (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (timing : T.Timed (Sample.fee C) P) (hp : p.Prime) (big : M ≤ p.size)
    (price : Charge T p) (rate : 1 ≤ 10*(P.tree p).mass) :
    (P.tree p).Pays p.size := by
  let t := P.tree p
  let H := Sample.generated C K p.size
  let good := 11*p.size^2/20
  let bad := p.size^2/512
  have ho := Dispatch.Job.no_even_prime hp (by omega)
  have leaf (z) (mem : z ∈ t.leaves) :
      t.cost z ≤ H + (if t.accept z then good else bad) := by
    have len := (timing.leaf p z).mp mem
    have value := timing.accepts p z len
    have eq : t.cost z = H+T.used p z := by
      change (P.tree p).time z + z.length = _
      rw [timing.time p z len,T.exact_work big ho len,len]
      unfold H Sample.generated Sample.common
      omega
    rw [eq]
    apply Nat.add_le_add_left
    unfold Engine.used
    split
    · exact Nat.zero_le _
    next no =>
      have live' : live F M (Sample.width C) p z := ⟨big,ho,len,Bool.eq_false_iff.mpr no⟩
      have same : t.accept z = T.yes p (F.word p z) := by
        apply value.trans
        simp [Engine.answer,not_lt.mpr big,ho,Engine.ok,no]
      rw [same]
      exact price z live'
  refine Tree.pays_of_bounds (s := ((H+good:ℕ):ℚ)) (f := ((H+bad:ℕ):ℚ)) ?_ ?_ ?_
  · intro z h
    obtain ⟨mem,acc⟩ := Finset.mem_filter.mp h
    have hi := leaf z mem
    rw [ite_eq_left acc] at hi
    exact_mod_cast hi
  · intro z h
    obtain ⟨mem,reject⟩ := Finset.mem_filter.mp h
    have hi := leaf z mem
    rw [ite_eq_right reject] at hi
    exact_mod_cast hi
  · have enough : H+good+9*(H+bad) < CM.U p.size :=
      (room hc hk (hm.trans big)).trans_le (CM.V_le_U _)
    have sq : ((H+good:ℕ):ℚ)+9*((H+bad:ℕ):ℚ) < CM.U p.size := by exact_mod_cast enough
    have pos : 0 < t.mass := by change 1 ≤ 10*t.mass at rate;linarith
    have le : 1-t.mass ≤ 9*t.mass := by change 1 ≤ 10*t.mass at rate;linarith
    change (1-t.mass)*_ < t.mass*_
    nlinarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α := ℚ) (H+bad)),
      mul_lt_mul_of_pos_left sq pos]

theorem frozen [Fintype S] {a : ℕ} (hc : C ≤ 32) (lo : 0 < C) (need : F.need ≤ 18)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (safe : T.Safe)
    (rate : ∀ p : ℕ, p.Prime → M ≤ p.size →
      1 ≤ 10*((Sample.plan T hk hm (Sample.fits hc lo (by omega) need)).tree p).mass)
    (price : ∀ p : ℕ, p.Prime → M ≤ p.size → Charge T p)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee C) n a) : D3.Frozen := by
  have h := Sample.schedule T hk hm (Sample.fits hc lo (by omega) need)
  exact h.assemble (a := 0) (Sample.lengths hc) (Sample.rent hc hk hm) safe
    (fun p hp hb => tenth hc hk hm h hp hb (price p hp hb) (rate p hp hb))
    (fun p hp hb => due hc hk hm hb (price p hp hb)) e3

end BitRace.Brief.Fraction
