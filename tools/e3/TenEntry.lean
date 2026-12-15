import tools.e3.TenBench

/-! 全一串在换帧的块长预判中不会命中。实际标记原样进入十列压缩窗口。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep ShapeTest.Power
open LucasSweep (Codec Full ready)
open LucasSegment.Band
open LucasWatch (Verdict)
open BitRace.Marked.MontGuard

theorem impossible {b k : ℕ} (hb : 2 ≤ b) (hh : 2 ≤ k) : ¬ Early.shape k (ones b) := by
  rintro ⟨t,eq⟩
  have low (k : ℕ) (h : 2 ≤ k) : 3 ≤ 2^k-1 ∧ (2^k-1)%4=3 := by
    have div : 4 ∣ 2^k := pow_dvd_pow 2 h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  unfold ones at eq
  have p := low _ hh
  have q := low _ hb
  have ht : 2 ≤ t := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ 1 by omega)
    have := Nat.mul_le_mul p.1 q.1
    omega
  have div : 4 ∣ 2^t := pow_dvd_pow 2 ht
  have rem := Nat.mod_eq_zero_of_dvd div
  rw [← eq,Nat.add_mod,Nat.mul_mod,p.2,q.2] at rem
  contradiction

theorem no_auto {b : ℕ} (hb : 2 ≤ b) : Early.auto (ones b)=false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact impossible hb (Early.range_span _).1 (Early.gate_iff.mp hit)

end BitRace.Replay.Composite.JetGate.TenFrame
