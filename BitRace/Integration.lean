import BitRace
import Conjectures.PrimeCertificates.FasterUniformBitRace

/-! 把逐位竞速的证明接到协作仓库的模型。所有时间界使用同一个机器实例。 -/

namespace BitRace.Integration

/-- B 的最小费用路径满足 C 所需的平方上界。 -/
theorem affordablePath {b : ℕ} (hb : 65 ≤ b) : AffordablePath b :=
  ⟨CM.canonicalPath b, CM.path_canonical b, (CM.bill_U b).trans_le (CM.U_le_square hb)⟩

/-- D3 的程序、证书与实际首次停机时间共同确定一对机器。 -/
def oneBitPair {k : ℕ} (gen ver : Code k) (u : ℕ → ℕ) : Machines where
  k := k
  h := k
  gen := gen
  ver := ver
  Z := OneBit.Z
  out := OneBit.out
  g := fun n _ => u n + 1
  ans := OneBit.ans
  v := fun n => Machines.verifyTime (u n)

/-- 无条件的机器正确性。最后一项给出这类封装的精确速度条件，没有假定其成立。 -/
theorem fixedPair :
    ∃ (M : Machines) (u : ℕ → ℕ), GeneratorCorrect M ∧ VerifierCorrect M ∧
      (∀ p : ℕ, p.Prime → M.G p = ((u p + 1 : ℕ) : ℚ)) ∧
      ∀ b ≥ 65, (GeneratorBound M b ∧ VerifierBound M b) ↔
        ∀ n : ℕ, n.size = b → u n + 2 < CM.V b := by
  obtain ⟨k, gen, ver, u, hp, correct, _, _, cost⟩ := D3.fixed_correct
  have hc := correct 65 le_rfl
  refine ⟨oneBitPair gen ver u, u, hc.2.1, hc.2.2, cost, fun b hb => ?_⟩
  refine Iff.trans ?_ (D3.pair_cm_iff hb (fun n => (hp n).1))
  exact ⟨fun h => ⟨CM.exists_path b, fun xs hx => ⟨h.1 xs hx, h.2 xs hx⟩⟩,
    fun h => ⟨fun xs hx => (h.2 xs hx).1, fun xs hx => (h.2 xs hx).2⟩⟩

/-- 任意机器都可只比较最低生成成本，不需要假定一位证书。 -/
theorem generatorBound_iff (M : Machines) (b : ℕ) :
    GeneratorBound M b ↔ ∀ p : ℕ, p.Prime → p.size = b → M.G p < (CM.U b : ℚ) :=
  ⟨fun h p hp hs => (CM.gen_iff b (M.G p)).mp (fun xs hx => h xs hx p hp hs),
   fun h xs hx p hp hs => (CM.gen_iff b (M.G p)).mpr (h p hp hs) xs hx⟩

/-- 核验的严格界只要求覆盖预算内的串。 -/
theorem verifierBound_iff (M : Machines) (b : ℕ) :
    VerifierBound M b ↔ ∀ n c, Nat.size n = b → List.length c ≤ budget b →
      M.v n c < CM.V b :=
  ⟨fun h n c hs hl => (CM.ver_iff b (M.v n c)).mp (fun xs hx => h xs hx n c hs hl),
   fun h xs hx n c hs hl => (CM.ver_iff b (M.v n c)).mpr (h n c hs hl) xs hx⟩

/-- C 允许有独立的起始位数。E、F 必须针对给出正确性证明的那一对机器。 -/
theorem frozen_of_bounds {M : Machines} {b₀ : ℕ} (h₀ : 65 ≤ b₀)
    (hg : GeneratorCorrect M) (hv : VerifierCorrect M)
    (hc : ∀ b ≥ b₀, MillerWitness b)
    (he : ∀ b ≥ b₀, VerifierBound M b) (hf : ∀ b ≥ b₀, GeneratorBound M b) :
    D3.Frozen := by
  have h := assemble h₀ hg hv (fun _ hb => affordablePath (h₀.trans hb)) hc he hf
  exact ⟨M.k, M.h, M.gen, M.ver, b₀, M.Z, M.out, M.g, M.ans, M.v, h⟩

end BitRace.Integration
