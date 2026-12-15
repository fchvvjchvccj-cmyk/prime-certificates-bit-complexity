import Conjectures.PrimeCertificates.FasterUniformBitRace.SkipElimination
import Conjectures.PrimeCertificates.FasterUniformBitRace.OneBitCorrectness

namespace BitRace.Machines

open BitRace.OneBit

variable {k b₀ : ℕ} {gen ver : Code k} {cost : ℕ → ℕ}

/-- 直接把精确时间填入 D1，生成时间在叶集外的取值无关紧要。 -/
theorem pair_correct (hb : 65 ≤ b₀) (h : ∀ n, PairAt gen ver n (cost n)) :
    Correct gen ver b₀ (fun n _ => cost n + 1) (fun n => verifyTime (cost n)) := by
  refine ⟨hb, fun n => ⟨weight_sum n, leaves_incomparable n, ?_, ok_nonempty,
    fun _ hz => success hz⟩, fun n c => ?_⟩
  · intro z hz
    rw [mem_Z.mp hz]
    exact (h n).1
  · exact ⟨((h n).2 c).1, ((h n).2 c).2, sound n c⟩

theorem expected_cost (cost : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    OneBit.G (fun n _ => cost n + 1) p = ((cost p + 1 : ℕ) : ℚ) :=
  G_eq _ hp

/-- 合法格式达到最大核验成本，非法串不论长度都不超过它。 -/
theorem worst_verify {u : ℕ} (hu : 0 < u) (c : Bits) :
    verifyTime u c ≤ u + 2 := by
  by_cases hc : c = [false]
  · simp [verifyTime, hc]
  · have := verifyTime_le u c hc
    omega

theorem verify_lt_iff {u b limit : ℕ} (hu : 0 < u) :
    (∀ c : Bits, c.length ≤ budget b → verifyTime u c < limit) ↔ u + 2 < limit := by
  constructor
  · intro h
    simpa [verifyTime] using h [false] (cert_length b).2
  · exact fun h c _ => lt_of_le_of_lt (worst_verify hu c) h

/-- 固定同一对压缩机器，给出 D1 正确性与逐输入多项式上界。 -/
theorem polynomial_correct :
    ∃ (k : ℕ) (gen ver : Code k) (cost : ℕ → ℕ) (C d : ℕ),
      0 < C ∧ (∀ n, PairAt gen ver n (cost n)) ∧
      (∀ b₀ ≥ 65, Correct gen ver b₀ (fun n _ => cost n + 1) (fun n => verifyTime (cost n))) ∧
      (∀ n, 0 < cost n ∧ cost n + 2 ≤ C * (n.size+1)^d) ∧
      (∀ n c, verifyTime (cost n) c ≤ C * (n.size+1)^d) := by
  obtain ⟨S, _, M, start, l, e, C, d, t, z, _, _, spec⟩ := compressed_machines
  let gen := UniformPair.compile e (compress M) (.inl start) true
  let ver := UniformPair.compile e (compress M) (.inl start) false
  let cost := fun n => t n - z n
  have pair : ∀ n, PairAt gen ver n (cost n) := fun n => (spec n).2.2.2
  have bound (n : ℕ) : 0 < cost n ∧ cost n + 2 ≤ (C+2) * (n.size+1)^d := by
    obtain ⟨_, lt, le, _⟩ := spec n
    have pos : 0 < (n.size+1)^d := by positivity
    unfold cost
    rw [add_mul]
    omega
  exact ⟨l, gen, ver, cost, C+2, d, by omega, pair, fun _ hb => pair_correct hb pair,
    bound, fun n c => (worst_verify (bound n).1 c).trans (bound n).2⟩

end BitRace.Machines
