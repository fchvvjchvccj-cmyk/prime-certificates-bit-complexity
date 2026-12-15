import tools.e3.QuartWire

/-! 从地址零和双空栈出发。两种门各有一份不依赖位长的固定程序。 -/
namespace BitRace.Replay.Composite.Third
open BitRace.EF.Criterion Sweep LucasSweep

def Timely (k : ℕ) (C : Code k) (n lim : ℕ) :=
  ∀ c, ∃ j ≤ lim, ∀ u, BitRace.run k C false n c u = if j ≤ u then some (false,[]) else none

theorem field_bound {n : ℕ} (hn : 0 < n) : 2^n.size ≤ 2*n := by
  have h := Nat.size_pos.mpr hn
  have a := Nat.lt_size.mp (show n.size-1 < n.size by omega)
  conv_lhs => rw [← Nat.sub_add_cancel h,pow_succ]
  exact (Nat.mul_le_mul_right 2 a).trans_eq (Nat.mul_comm _ _)

theorem step_eq (b : ℕ) : steps 16384 b = ForceLoop.cols b := by
  unfold steps ForceLoop.cols
  omega

set_option exponentiation.threshold 16384 in
theorem third_code : ∃ k, ∃ C : Code k, ∀ n p : ℕ, 131072 ≤ n.size →
    n ≡ 1 [MOD 6] → p.Prime → p ∣ n → (¬ 3 ∣ p-1) →
    Timely k C n (price n.size) ∧ price n.size < CM.V n.size := by
  obtain ⟨d⟩ := codec_exists 16384
  obtain ⟨k,C,h⟩ := frozen 16384 6 0 d (machine d id stop) (enter (start 16384)) (by decide)
  refine ⟨k,C,?_⟩
  intro n p big hit hp dv bad
  have hn : 3 ≤ n := by
    have := Nat.lt_size.mp (show 2 < n.size by omega)
    omega
  have odd : Odd n := Nat.odd_iff.mpr (hit.of_dvd (by decide : 2 ∣ 6))
  have co : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun h => (by decide : ¬3 ∣ 1) ((hit.dvd_iff (by decide : 3 ∣ 6)).mp h))
  have fit := LucasWatch.fit (by decide : 0 < 16384) odd.pos
  refine ⟨?_,(fits big).2⟩
  have e : price n.size = elapsed 16384 n.size 0 (fee 16384 (steps 16384 n.size)) := by
    rw [price,elapsed,step_eq,ForceLoop.load,ForceLoop.width,bits]
    ring
  rw [e]
  apply h _ _ hit
  intro x hx
  rw [step_eq]
  exact rejects (K:=8192) (x:=x) (n:=n) (N:=ForceLoop.cols n.size) d [] [] [] hn odd fit.1 fit.2.1
    (hx.trans_le (field_bound odd.pos)) co hp dv bad

set_option exponentiation.threshold 16384 in
theorem dyadic_code : ∃ k, ∃ C : Code k, ∀ n p : ℕ, 131072 ≤ n.size →
    n ≡ 1 [MOD 2^363] → p.Prime → p ∣ n → p ≡ 1+2^362 [MOD 2^363] →
    Timely k C n (ForceLoop.total n.size 362+1) ∧ ForceLoop.total n.size 362+1 < CM.V n.size := by
  obtain ⟨d⟩ := codec_exists 16384
  obtain ⟨k,C,h⟩ := frozen 16384 (2^363) 362 d (ForceLoop.code d) (ForceLoop.entry 16384) (by decide)
  refine ⟨k,C,?_⟩
  intro n p big hit hp dv shape
  have odd : Odd n := Nat.odd_iff.mpr (hit.of_dvd (by decide +kernel : 2 ∣ 2^363))
  have cap := ForceLoop.cap big
  have lb := CM.V_lower (by omega : 65 ≤ n.size)
  have sq := Nat.mul_le_mul big big
  rw [← pow_two] at sq
  refine ⟨?_,by omega⟩
  have e : ForceLoop.total n.size 362+1 =
      elapsed 16384 n.size 362 (ForceLoop.fee 16384 (steps 16384 n.size) 362) := by
    rw [elapsed,step_eq,ForceLoop.total,ForceLoop.load,ForceLoop.width,bits]
    ring
  rw [e]
  apply h _ _ hit
  intro x hx
  rw [step_eq,tapeFor_succ]
  exact ForceLoop.rejected (s:=361) (n:=n) (x:=x) (u:=[]) (a:=[]) d (by decide) odd
    (hx.trans_le (field_bound odd.pos)) hp dv shape

end BitRace.Replay.Composite.Third
