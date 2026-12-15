import Conjectures.PrimeCertificates.FasterUniformBitRace.FirstHalt
import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Decision

namespace BitRace.Machines

open UniformPair

theorem models :
    BitRace.Bits = UniformPair.Bits ∧ BitRace.Code = UniformPair.Code ∧
    @BitRace.loop = @UniformPair.loop ∧ BitRace.run = UniformPair.run :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem prime_decider : Decides (fun n => decide n.Prime) :=
  necessary Flow.uniform

variable {σ : Type} {k : ℕ}

/-- 对任意有限控制一次选定地址表，入口总是零。 -/
theorem addresses (σ : Type) [Fintype σ] :
    ∃ (k : ℕ) (e : Addr σ ≃ Fin (k+1)), e none = 0 := by
  classical
  let k := Fintype.card σ * 2 + 2
  let e : Addr σ ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by simp [Addr, k]; omega)
  exact ⟨k, e.trans (Equiv.swap (e none) 0), by simp⟩

/-- 仅观察前两格，计入拒绝停机指令。合法串的值不使用。 -/
def rejectTime : BitRace.Bits → ℕ
  | false :: _ :: _ => 3
  | [] => 2
  | true :: _ => 2
  | [false] => 2

theorem rejectTime_le (w : BitRace.Bits) : rejectTime w ≤ 3 := by
  unfold rejectTime
  split <;> decide

variable (e : Addr σ ≃ Fin (k+1)) (P : σ → Cmd σ) (q : σ) (h0 : e none = 0)
include h0

theorem generate_step (n u : ℕ) :
    BitRace.run k (compile e P q true) true n [] (u+1) =
      BitRace.loop (compile e P q true) true u (e (active q)) n.bits [] [] [] [false] := by
  simp only [BitRace.run_eq_loop]
  rw [← h0, BitRace.loop_step, compile_at, instruction]
  rfl

theorem verify_step (n u : ℕ) :
    BitRace.run k (compile e P q false) false n [false] (u+2) =
      BitRace.loop (compile e P q false) false u (e (active q)) n.bits [] [] [] [] := by
  simp only [BitRace.run_eq_loop]
  rw [← h0, BitRace.loop_step, compile_at, instruction]
  change BitRace.loop _ false (u+1) (e second) n.bits [] [] [] [] = _
  rw [BitRace.loop_step, compile_at, second, instruction]
  rfl

theorem reject_exact (n : ℕ) (w : BitRace.Bits) (hw : w ≠ [false]) :
    BitRace.run k (compile e P q false) false n w (rejectTime w) = some (false, []) ∧
    BitRace.run k (compile e P q false) false n w (rejectTime w - 1) = none := by
  have no (w : BitRace.Bits) :
      BitRace.loop (compile e P q false) false 1 (e reject) n.bits w [] [] [] =
        some (false, []) := by
    rw [BitRace.loop_step, compile_at, reject, instruction]
    rfl
  simp only [BitRace.run_eq_loop]
  rw [← h0]
  match w with
  | [] | true :: _ =>
    constructor <;> rw [rejectTime, BitRace.loop_step, compile_at, instruction]
    · exact no _
    · rfl
  | [false] => exact (hw rfl).elim
  | false :: y :: xs =>
    constructor
    · rw [rejectTime, BitRace.loop_step, compile_at, instruction]
      change BitRace.loop _ false 2 (e second) n.bits (y :: xs) [] [] [] = _
      rw [BitRace.loop_step, compile_at, second, instruction]
      exact no xs
    · rw [rejectTime, BitRace.loop_step, compile_at, instruction]
      change BitRace.loop _ false 1 (e second) n.bits (y :: xs) [] [] [] = _
      rw [BitRace.loop_step, compile_at, second, instruction]
      rfl

omit h0

/-- 两台机器共享固定程序表，每次从各自的空工作栈开始。 -/
theorem one_bit_machines :
    ∃ (k h : ℕ) (gen : BitRace.Code k) (ver : BitRace.Code h)
      (tg : ℕ → ℕ) (tv : ℕ → BitRace.Bits → ℕ),
      (∀ n, BitRace.run k gen true n [] (tg n) = some (decide n.Prime, [false])) ∧
      (∀ n c, BitRace.run h ver false n c (tv n c) =
        some ((if c = [false] then decide n.Prime else false), [])) ∧
      (∀ n c, c ≠ [false] → tv n c ≤ 3) := by
  obtain ⟨S, inst, M, start, C, d, _, good⟩ := prime_decider
  obtain ⟨l, g, hg⟩ := addresses S
  let T := fun n : ℕ => 2 * (C * (n.size+1)^d) + 3
  let gen := compile g M start true
  let ver := compile g M start false
  refine ⟨l, l, gen, ver, fun n => firstTime gen true n [],
    fun n c => firstTime ver false n c, ?_, ?_, ?_⟩
  · intro n
    exact (firstTime_spec (generate g M start hg (good n) (le_refl (T n)))).2.2.1
  · intro n c
    have h := verify g M start hg (good n) (le_refl (T n)) c
    rw [← models.2.2.2] at h
    exact (firstTime_spec h).2.2.1
  · intro n c hc
    exact (firstTime_spec (reject_exact g M start hg n c hc).1).2.1.trans (rejectTime_le c)

end BitRace.Machines
