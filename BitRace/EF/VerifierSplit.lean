import BitRace.EF.Verifier
import BitRace.EF.ReadCost
import BitRace.EF.Generator

/-! E 的等价拆分。前三类时间界适用于任意候选。最后的叶子归约只用于有重放计时证明的候选。 -/

namespace BitRace.EF

/-- 在限时内最多读取 V(b) - 2 个证书位，因为至少还要执行一次停机指令。 -/
private theorem all_of_cutoff (P : Candidate) (b L : ℕ) (hL : CM.V b ≤ L + 2)
    (h : ∀ (n : ℕ) (c : Bits), n.size = b → c.length ≤ L → P.M.v n c < CM.V b) :
    ∀ (n : ℕ) (c : Bits), n.size = b → P.M.v n c < CM.V b := by
  intro n c hs
  by_cases hc : c.length ≤ L
  · exact h n c hs hc
  have hlen : (c.take L).length = L := by rw [List.length_take, min_eq_left (by omega)]
  have ht := h n (c.take L) hs hlen.le
  have hr := run_append_of_short (c.drop L) (P.verifier n (c.take L)).1 (by omega)
  rw [List.take_append_drop] at hr
  have first := (firstTime_spec hr).2.1
  rw [(Integration.first_times P.generator P.verifier).2 n c] at first
  exact lt_of_le_of_lt first ht

/-- 原题只对预算内的串限时，但静态预算足以覆盖核验机在时限内能读到的全部位。 -/
theorem verifyAt_iff_all (P : Candidate) {b : ℕ} (hb : 65 ≤ b) :
    VerifyAt P.M b ↔ ∀ (n : ℕ) (c : Bits), n.size = b → P.M.v n c < CM.V b := by
  rw [verifyAt_iff P b, Integration.verifierBound_iff]
  refine ⟨all_of_cutoff P b (budget b) ?_, fun h n c hs _ => h n c hs⟩
  have h := (CM.V_le_U b).trans (CM.U_le_square hb)
  unfold budget
  nlinarith

/-- 必须保留所有较短的串，因为它们可以提前触发读空分支。 -/
theorem verifyAt_iff_short (P : Candidate) {b : ℕ} (hb : 65 ≤ b) :
    VerifyAt P.M b ↔ ∀ (n : ℕ) (c : Bits), n.size = b → c.length ≤ CM.V b - 2 →
      P.M.v n c < CM.V b := by
  rw [verifyAt_iff_all P hb]
  exact ⟨fun h n c hs _ => h n c hs, all_of_cutoff P b _ (by omega)⟩

/-- 每一类输入可单独选择起点。计时函数由候选或已验证的重放公式给定。 -/
def TimeJob (cost : ℕ → Bits → ℕ) (domain : ℕ → Bits → Prop) : Prop :=
  ∃ e, ∀ b ≥ e, ∀ (n : ℕ) (c : Bits), n.size = b → domain n c → cost n c < CM.V b

/-- 同一份分类同时适用于任意证书和完整随机叶。非素数一侧覆盖所有标志。 -/
theorem timeJob_iff_cases (cost : ℕ → Bits → ℕ) (domain : ℕ → Bits → Prop)
    (flag : ℕ → Bits → Bool) :
    TimeJob cost domain ↔
      TimeJob cost (fun n c => domain n c ∧ n.Prime ∧ flag n c = true) ∧
      TimeJob cost (fun n c => domain n c ∧ n.Prime ∧ flag n c = false) ∧
      TimeJob cost (fun n c => domain n c ∧ ¬ n.Prime) := by
  constructor
  · rintro ⟨e, h⟩
    exact ⟨⟨e, fun b hb n c hs hd => h b hb n c hs hd.1⟩,
      ⟨e, fun b hb n c hs hd => h b hb n c hs hd.1⟩,
      ⟨e, fun b hb n c hs hd => h b hb n c hs hd.1⟩⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
    refine ⟨max i (max j k), ?_⟩
    intro b hb n c hs hd
    by_cases hp : n.Prime
    · cases ha : flag n c with
      | true => exact hi b (by omega) n c hs ⟨hd, hp, ha⟩
      | false => exact hj b (by omega) n c hs ⟨hd, hp, ha⟩
    · exact hk b (by omega) n c hs ⟨hd, hp⟩

/-- E1 覆盖核验机接受的所有证书，含制证机从未输出过的证书。 -/
def AcceptedJob (P : Candidate) : Prop :=
  TimeJob P.M.v (fun n c => n.Prime ∧ (P.M.ans n c).1 = true)

/-- E2 覆盖素数输入下的全部拒绝路径，包含截断、伪造和多余尾串。 -/
def PrimeRejectJob (P : Candidate) : Prop :=
  TimeJob P.M.v (fun n c => n.Prime ∧ (P.M.ans n c).1 = false)

/-- E3 覆盖非素数输入上的任意串。拒绝标志由核验正确性保证。 -/
def NonprimeJob (P : Candidate) : Prop :=
  TimeJob P.M.v (fun n _ => ¬ n.Prime)

/-- 同一候选上的三份证明恰好给出 E，无须预设证书格式或制证算法。 -/
theorem verifierJob_iff_cases (P : Candidate) :
    VerifierJob P ↔ AcceptedJob P ∧ PrimeRejectJob P ∧ NonprimeJob P := by
  have h : VerifierJob P ↔ TimeJob P.M.v (fun _ _ => True) := by
    constructor
    · rintro ⟨e, he⟩
      exact ⟨max 65 e, fun b hb n c hs _ =>
        (verifyAt_iff_all P (show 65 ≤ b by omega)).mp (he b (by omega)) n c hs⟩
    · rintro ⟨e, he⟩
      exact ⟨max 65 e, fun b hb => (verifyAt_iff_all P (show 65 ≤ b by omega)).mpr
        (fun n c hs => he b (by omega) n c hs trivial)⟩
  rw [h]
  simpa only [true_and, AcceptedJob, PrimeRejectJob, NonprimeJob] using
    timeJob_iff_cases P.M.v (fun _ _ => True) (fun n c => (P.M.ans n c).1)

/-- 叶集的前缀无关性和总权重一保证任意串都与某个叶子前缀可比。
    否则可加入该串，得到违反 Kraft 不等式的前缀码。 -/
theorem leaf_comparable {M : Machines} (hg : GeneratorCorrect M) (n : ℕ) (c : Bits) :
    ∃ z ∈ M.Z n, z <+: c ∨ c <+: z := by
  by_contra h
  have hc : c ∉ M.Z n := fun hz => h ⟨c, hz, .inl (List.prefix_refl c)⟩
  have hp : InformationTheory.IsPrefixFree (↑(insert c (M.Z n)) : Set Bits) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact (h ⟨y, hy, .inr hxy⟩).elim
    · exact (h ⟨x, hx, .inl hxy⟩).elim
    · exact (hg n).2.1 x hx y hy hxy
  have hle : ∑ z ∈ insert c (M.Z n), (weight z : ℝ) ≤ 1 := by
    simpa [weight, div_pow] using hp.finsetSum_one_div_card_pow_length_le_one
  have hsum : ∑ z ∈ M.Z n, (weight z : ℝ) = 1 := by exact_mod_cast (hg n).1
  rw [Finset.sum_insert hc, hsum] at hle
  have hpos : 0 < (weight c : ℝ) := by exact_mod_cast weight_pos c
  linarith

/-- 重放方案要另证的计时接口。核心步数 t 包含停机。完整叶及其延长串
    只多探测一次串尾，真前缀在首次缺位时转入拒绝停机。 -/
structure ReplayTiming (M : Machines) (t : ℕ → Bits → ℕ) : Prop where
  full : ∀ n, ∀ z ∈ M.Z n, ∀ d : Bits, M.v n (z ++ d) = t n z + 1
  cut : ∀ n, ∀ z ∈ M.Z n, ∀ c : Bits, c <+: z → c ≠ z → M.v n c ≤ t n z

/-- 对满足重放计时接口的候选，只需估计完整叶。失败叶及超长叶也在量词内。 -/
theorem verifierJob_iff_leaves (P : Candidate) {t : ℕ → Bits → ℕ}
    (hr : ReplayTiming P.M t) :
    VerifierJob P ↔ TimeJob (fun n z => t n z + 1) (fun n z => z ∈ P.M.Z n) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨max 65 e, ?_⟩
    intro b hb n z hs hz
    have hall := (verifyAt_iff_all P (show 65 ≤ b by omega)).mp (he b (by omega))
    change t n z + 1 < CM.V b
    rw [← hr.full n z hz []]
    exact hall n (z ++ []) hs
  · rintro ⟨e, he⟩
    refine ⟨max 65 e, fun b hb => (verifyAt_iff_all P (show 65 ≤ b by omega)).mpr ?_⟩
    intro n c hs
    obtain ⟨z, hz, hzc | hcz⟩ := leaf_comparable P.generator n c
    · obtain ⟨d, rfl⟩ := hzc
      rw [hr.full n z hz d]
      exact he b (by omega) n z hs hz
    · have ht : t n z + 1 < CM.V b := he b (by omega) n z hs hz
      by_cases h : c = z
      · rw [← hr.full n z hz [], List.append_nil] at ht
        exact h.symm ▸ ht
      · exact lt_of_le_of_lt (hr.cut n z hz c hcz h) (Nat.lt_of_succ_lt ht)

/-- 重放时改按完整叶的制证标志分工。三项合取等价于 E，单项不与证书分类逐一等价。 -/
theorem verifierJob_iff_leaf_cases (P : Candidate) {t : ℕ → Bits → ℕ}
    (hr : ReplayTiming P.M t) :
    let cost := fun n z => t n z + 1
    VerifierJob P ↔
      TimeJob cost (fun n z => z ∈ P.M.Z n ∧ n.Prime ∧ (P.M.out n z).1 = true) ∧
      TimeJob cost (fun n z => z ∈ P.M.Z n ∧ n.Prime ∧ (P.M.out n z).1 = false) ∧
      TimeJob cost (fun n z => z ∈ P.M.Z n ∧ ¬ n.Prime) :=
  (verifierJob_iff_leaves P hr).trans
    (timeJob_iff_cases _ _ (fun n z => (P.M.out n z).1))

end BitRace.EF
