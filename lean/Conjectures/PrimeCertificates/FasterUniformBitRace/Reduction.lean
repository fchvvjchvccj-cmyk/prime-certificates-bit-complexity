import Conjectures.PrimeCertificates.FasterUniformBitRace.OneBitPair
import Conjectures.PrimeCertificates.FasterUniformBitRace.CMPath

namespace BitRace.D3

open OneBit
open Machines hiding G ok

/-- 同一对固定程序同时满足全部非竞速条件。时间是首次停机步数。 -/
theorem fixed_correct :
    ∃ (k : ℕ) (gen ver : Code k) (u : ℕ → ℕ),
      (∀ n, 0 < u n ∧ PairAt gen ver n (u n)) ∧
      (∀ b₀ ≥ 65, Correct gen ver b₀ (fun n _ => u n + 1) (fun n => verifyTime (u n))) ∧
      (∀ n, firstTime gen true n [] = u n + 1) ∧
      (∀ n c, firstTime ver false n c = verifyTime (u n) c) ∧
      (∀ p : ℕ, p.Prime → G (fun n _ => u n + 1) p = ((u p + 1 : ℕ) : ℚ)) := by
  obtain ⟨k, gen, ver, u, _, _, _, pair, correct, pos, _⟩ := polynomial_correct
  exact ⟨k, gen, ver, u, fun n => ⟨(pos n).1, pair n⟩, correct,
    fun n => (pair n).1.time, fun n c => ((pair n).2 c).time,
    fun _ hp => expected_cost u hp⟩

def CMAt (b : ℕ) (g v : ℕ → Bits → ℕ) : Prop :=
  (∃ xs, CM.path b xs) ∧
  ∀ xs, CM.path b xs →
    (∀ p : ℕ, p.Prime → p.size = b → G g p < (CM.bill b xs 1 : ℚ)) ∧
    (∀ (n : ℕ) (c : Bits), n.size = b → c.length ≤ budget b → v n c < CM.bill b xs 0)

/-- 对一位方案的实际叶时间与核验时间，两条严格界恰好等价于整个路径条件。 -/
theorem cm_iff_times (b : ℕ) (g v : ℕ → Bits → ℕ) :
    CMAt b g v ↔
      (∀ p : ℕ, p.Prime → p.size = b → g p [] < CM.U b) ∧
      (∀ (n : ℕ) (c : Bits), n.size = b → c.length ≤ budget b → v n c < CM.V b) := by
  refine (CM.cm_iff b (G g) v budget).trans (and_congr ?_ Iff.rfl)
  constructor
  · intro h p hp hs
    have lt := h p hp hs
    rw [G_eq g hp] at lt
    exact_mod_cast lt
  · intro h p hp hs
    rw [G_eq g hp]
    exact_mod_cast h p hp hs

/-- 保留同一对程序和同一组时间，暂不加入 Miller 比较。 -/
def Wins {k h : ℕ} (gen : Code k) (ver : Code h) : Prop :=
  ∃ (b₀ : ℕ) (g v : ℕ → Bits → ℕ), Correct gen ver b₀ g v ∧ ∀ b ≥ b₀, CMAt b g v

/-- 任意固定一位机器对，给足步数的运行等式即可，两个起点可以不同。 -/
theorem cm_of_bounds {k h : ℕ} {gen : Code k} {ver : Code h}
    {tg : ℕ → ℕ} {tv : ℕ → Bits → ℕ}
    (hg : ∀ n, run k gen true n [] (tg n) = some (decide n.Prime, [false]))
    (hv : ∀ n c, run h ver false n c (tv n c) = some (ans n c))
    (hf : ∃ f, ∀ b ≥ f, ∀ p : ℕ, p.Prime → p.size = b → tg p < CM.U b)
    (he : ∃ e, ∀ b ≥ e, ∀ (n : ℕ) (c : Bits),
      n.size = b → c.length ≤ budget b → tv n c < CM.V b) :
    Wins gen ver := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨e, he⟩ := he
  let b₀ := max 65 (max f e)
  obtain ⟨g, v, hc, ht⟩ := reduction (show 65 ≤ b₀ from le_max_left _ _) hg hv
  refine ⟨b₀, g, v, hc, fun b hb => (cm_iff_times b g v).mpr ⟨?_, ?_⟩⟩
  · exact fun p hp hs => lt_of_le_of_lt (ht.1 p) (hf b (by unfold b₀ at hb; omega) p hp hs)
  · exact fun n c hs hl => ht.v_lt (he b (by unfold b₀ at hb; omega) n c hs hl)

/-- 只对 D2 的计时方式成立。合法格式在每个输入上都达到核验最坏值。 -/
theorem pair_cm_iff {b : ℕ} (hb : 65 ≤ b) {u : ℕ → ℕ} (pos : ∀ n, 0 < u n) :
    CMAt b (fun n _ => u n + 1) (fun n => verifyTime (u n)) ↔
      ∀ n : ℕ, n.size = b → u n + 2 < CM.V b := by
  rw [cm_iff_times]
  constructor
  · intro h n hs
    exact (verify_lt_iff (b := b) (pos n)).mp (fun c => h.2 n c hs)
  · intro h
    refine ⟨fun p _ hs => ?_, fun n c hs hl => (verify_lt_iff (pos n)).mpr (h n hs) c hl⟩
    exact (Nat.lt_succ_self (u p + 1)).trans ((h p hs).trans (CM.V_lt_U hb))

def Fast (u : ℕ → ℕ) : Prop :=
  ∃ b₀, ∀ b ≥ b₀, ∀ n : ℕ, n.size = b → u n + 2 < CM.V b

theorem wins_of_pair {k : ℕ} {gen ver : Code k} {u : ℕ → ℕ}
    (pair : ∀ n, PairAt gen ver n (u n)) (pos : ∀ n, 0 < u n) (speed : Fast u) :
    Wins gen ver := by
  obtain ⟨m, speed⟩ := speed
  refine ⟨max 65 m, _, _, pair_correct (le_max_left _ _) pair, fun b hb => ?_⟩
  exact (pair_cm_iff ((le_max_left _ _).trans hb) pos).mpr
    (speed b ((le_max_right _ _).trans hb))

def HasWinner : Prop := ∃ (k h : ℕ) (gen : Code k) (ver : Code h), Wins gen ver

variable {S : Type} [Fintype S] {M : S → UniformPair.Cmd S} {start : S} {t a : ℕ → ℕ}

/-- 原编译器每条空跳转多花一步。有限程序和入口在输入之前选定。 -/
theorem cm_of_trace
    (trace : ∀ n : ℕ, Trace M (decide n.Prime) start n.bits [] [] (t n) (a n))
    (speed : Fast (fun n => t n + a n)) : HasWinner := by
  obtain ⟨k, e, h0⟩ := addresses S
  refine ⟨k, k, UniformPair.compile e M start true, UniformPair.compile e M start false,
    wins_of_pair (fun n => (trace n).pair e start h0) (fun n => ?_) speed⟩
  have := (trace n).lt
  omega

/-- 压缩保留全部有效指令。这里 t 仍是原机时间。 -/
theorem cm_of_compressed_trace
    (trace : ∀ n : ℕ, Trace M (decide n.Prime) start n.bits [] [] (t n) (a n))
    (speed : Fast (fun n => t n - a n)) : HasWinner := by
  exact cm_of_trace (fun n => (trace n).compressed) speed

/-- 只需给出逐输入的停机上界，无需另行数空跳转。 -/
def FastDecider : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (P : σ → UniformPair.Cmd σ) (q : σ) (time : ℕ → ℕ),
    (∀ n : ℕ, UniformPair.eval P (time n) q n.bits [] [] = some (decide n.Prime)) ∧ Fast time

theorem cm_of_decider (h : FastDecider) : HasWinner := by
  obtain ⟨σ, inst, P, q, time, ok, m, speed⟩ := h
  choose steps skips spec using fun n => trace_of_eval (ok n)
  refine cm_of_compressed_trace (fun n => (spec n).2) ⟨m, fun b hb n hs => ?_⟩
  exact lt_of_le_of_lt (Nat.add_le_add_right ((Nat.sub_le _ _).trans (spec n).1) 2)
    (speed b hb n hs)

noncomputable def miller (p : ℕ) : ℕ :=
  let d := (p-1) / 2^((p-1).factorization 2)
  let cap := min (p-2) ⌊2 * (Real.log p)^2⌋₊
  (cap-1) * (d.size-1) * p.size

/-- C 的独立数论前提，每个位数只需一个见证。 -/
def MillerWitness : Prop := ∀ b : ℕ, 65 ≤ b → ∃ p : ℕ, p.Prime ∧ p.size = b ∧ b^2 ≤ miller p

theorem miller_of_cm (w : MillerWitness) {b : ℕ} (hb : 65 ≤ b)
    {g v : ℕ → Bits → ℕ} (cm : CMAt b g v) :
    ∃ p : ℕ, p.Prime ∧ p.size = b ∧
      ∀ r : ℕ, r.Prime → r.size = b → G g r < (miller p : ℚ) := by
  obtain ⟨p, hp, hs, high⟩ := w b hb
  have low := ((CM.cm_iff b (G g) v budget).mp cm).1
  exact ⟨p, hp, hs, fun r hr hsize =>
    (low r hr hsize).trans_le (Nat.cast_le.mpr ((CM.U_le_square hb).trans high))⟩

end BitRace.D3
