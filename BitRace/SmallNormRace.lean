import BitRace.Replay.LocalReject
import BitRace.Replay.LocalLimit

/-! Full local and global criterion with bounded box coefficients
and bounded polynomial degrees. -/
namespace BitRace.LocalNorm.Short
open Polynomial Finset DigitClass
variable {n h : ℕ} {S : Finset ℕ} {f : ℕ → ℤ[X]}

def Checked (n : ℕ) (S : Finset ℕ) (f : ℕ → ℤ[X]) :=
  LocalNorm.Check n S f ∧ ∀ h ∈ S, Small n h (f h)

def Found (n : ℕ) := ∃ S f, Checked n S f

theorem bounded (ok : Checked n S f) (mem : h ∈ S) :
    (f h).natDegree ≤ 2*h ∧
      ∀ i, ((f h).coeff i).natAbs.size ≤ block n h + h.size + 2 := by
  obtain ⟨degree,ht⟩ := ok.2 h mem
  have pos := (ok.1.2.1 h mem).1
  exact ⟨degree,fun i => Nat.size_le.mpr ((ht i).trans_lt (Nat.size_le.mp (size n pos)))⟩

theorem complete (hp : n.Prime) (pos : ∀ h ∈ S, 0 < h) (div : S.lcm id ∣ n-1)
    (big : sizeGate n ≤ S.lcm id) :
    ∃ f, Checked n S f := by
  have each (h : ℕ) : ∃ w, h ∈ S → Pass n h w ∧ Small n h w := by
    by_cases mem : h ∈ S
    · obtain ⟨w,ok⟩ := available hp (pos h mem) (lcm_dvd_iff.mp div h mem)
      exact ⟨w,fun _ => ok⟩
    exact ⟨0,fun hit => (mem hit).elim⟩
  choose w hw using each
  exact ⟨w,⟨hp.two_le,fun h mem => (hw h mem).1,Lifting.direct hp div big⟩,
    fun h mem => (hw h mem).2⟩

theorem sound (h : Found n) : n.Prime := by
  obtain ⟨S,f,ok,_⟩ := h
  exact LocalNorm.sound ⟨S,f,ok⟩

theorem exactness (hb : 65 ≤ n.size) : n.Prime ↔ Found n := by
  refine ⟨fun hp => ?_,sound⟩
  refine ⟨{n-1},complete hp ?_ ?_ ?_⟩
  · intro h mem
    rw [mem_singleton.mp mem]
    have := hp.one_lt
    omega
  · simp
  · simpa using (eligible hb).2

open Replay Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

theorem frozen [Fintype S] (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z → (T.yes n z = true ↔ Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : D3.Frozen := by
  apply Brief.frozen T hk hm _ _ limit e3
  · intro n z hit yes
    exact sound ((solve n z hit).mp yes)
  · intro p hp hb z hit
    exact (solve p z hit).mpr ((exactness (by omega)).mp hp)

end BitRace.LocalNorm.Short
