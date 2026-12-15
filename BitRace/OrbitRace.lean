import BitRace.Replay.PeriodSupport
import BitRace.Replay.PeriodShift

/-! A bounded list of small cyclotomic tests suffices for every
prime. The final power orbit still needs an efficient scan. -/
namespace BitRace.PowerClass
open Polynomial
variable {n h : ℕ} {P : (ZMod n)[X]}

theorem Pass.short (ok : Pass n h P) : P.natDegree < h := by
  obtain ⟨hi,cop,_,eq,_,_⟩ := ok
  have pos : 0 < h := by omega
  have d : period n h ∣ h.totient := (returns pos cop).mpr (Nat.ModEq.pow_totient cop)
  rw [eq]
  exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.totient_pos.mpr pos) d) (Nat.totient_lt h hi)

theorem permuted (n h : ℕ) (P : (ZMod n)[X]) :
    Pass n h P ↔ 1 < h ∧ n.Coprime h ∧ P.Monic ∧ P.natDegree = period n h ∧
    P ∣ cyclotomic h (ZMod n) ∧ P ∣ rotate n h P := by
  unfold Pass
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun div => equivalent div

def Found (n : ℕ) :=
  ∃ T : Plan n, Checked n T ∧ limit (threshold n^2) T ∧ count T ≤ threshold n^2

theorem sound (h : Found n) : n.Prime := by
  obtain ⟨_,ok,_⟩ := h
  exact exact_plan ok

theorem exactness (hb : 65 ≤ n.size) : n.Prime ↔ Found n :=
  ⟨fun hp => supply hp hb,sound⟩

open Replay Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

theorem frozen [Fintype S] (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, Focus.live (Brief.keep K) M (Sample.width 0) n z → (T.yes n z = true ↔ Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : D3.Frozen := by
  apply Brief.frozen T hk hm _ _ limit e3
  · intro n z hit yes
    exact sound ((solve n z hit).mp yes)
  · intro p hp hb z hit
    exact (solve p z hit).mpr ((exactness (by omega)).mp hp)

end BitRace.PowerClass
