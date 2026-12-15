import BitRace.Replay.LocalWidths

/-! Select the halving procedure exactly for the dyadic orders. -/
namespace BitRace.LocalNorm.Halve
open Finset Polynomial DigitClass
variable {h n : ℕ}

def depth (h : ℕ) := h.size-2

theorem depth_order (k : ℕ) : depth (order k) = k := by
  rw [depth,order,Nat.size_pow]
  omega

def Test (n h : ℕ) (f : ℤ[X]) :=
  if h = order (depth h) then Good n (depth h) f else Pass n h f

theorem native (n k : ℕ) (f : ℤ[X]) :
    Test n (order k) f ↔ Good n k f := by rw [Test,depth_order,ite_eq_left rfl]

theorem test_iff (n h : ℕ) (f : ℤ[X]) :
    Test n h f ↔ Pass n h f := by
  rw [Test]
  split
  next e => rw [iff_pass,← e]
  · exact Iff.rfl

def Checked (n : ℕ) (S : Finset ℕ) (f : ℕ → ℤ[X]) :=
  2 ≤ n ∧ (∀ h ∈ S, Test n h (f h)) ∧ Lifting.Check n (S.lcm id) ∧
    ∀ h ∈ S, Short.Small n h (f h)

theorem checked_iff (n : ℕ) (S : Finset ℕ) (f : ℕ → ℤ[X]) :
    Checked n S f ↔ Short.Checked n S f := by
  simp only [Checked,Short.Checked,LocalNorm.Check,Family,test_iff,and_assoc]

def Found (n : ℕ) := ∃ S f, Checked n S f

theorem same (n : ℕ) : Found n ↔ Short.Found n := by
  simp only [Found,Short.Found,checked_iff]

theorem sound (hit : Found n) : n.Prime := Short.sound ((same n).mp hit)

theorem exactness (hb : 65 ≤ n.size) : n.Prime ↔ Found n :=
  (Short.exactness hb).trans (same n).symm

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

end BitRace.LocalNorm.Halve
