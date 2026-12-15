import Mathlib
import BitRace.Model

namespace BitRace

def loop {k : ℕ} (P : Code k) (coins : Bool) (t : ℕ) :=
  Nat.rec (motive := fun _ => Fin (k+1) → Bits → Bits → Bits → Bits → Bits →
      Option (Bool × Bits))
    (fun _ _ _ _ _ _ => none)
    (fun _ recStep pc x y a b o =>
      let ins := P pc
      let bit := ins.2.1
      let jump := ins.2.2
      let go := recStep (jump none)
      match ins.1.val with
      | 0 => if coins && !y.isEmpty then none else some (bit,o.reverse)
      | 1 => recStep (jump x.head?) x.tail y a b o
      | 2 => if coins && y.isEmpty then none else recStep (jump y.head?) x y.tail a b o
      | 3 => go x y (bit::a) b o
      | 4 => recStep (jump a.head?) x y a.tail b o
      | 5 => go x y a (bit::b) o
      | 6 => recStep (jump b.head?) x y a b.tail o
      | _ => go x y a b (bit::o)) t

/-- 共有模型的局部循环与首次停机证明所用的逐步解释器定义相等。 -/
theorem run_eq_loop (k : ℕ) (P : Code k) (coins : Bool) (n : ℕ) (w : Bits) (t : ℕ) :
    run k P coins n w t = loop P coins t 0 n.bits w [] [] [] := rfl

theorem loop_step {k : ℕ} (P : Code k) (coins : Bool) (t : ℕ) (pc : Fin (k+1))
    (x y a b o : Bits) : loop P coins (t+1) pc x y a b o =
    let ins := P pc
    let bit := ins.2.1
    let jump := ins.2.2
    let go := loop P coins t (jump none)
    match ins.1.val with
    | 0 => if coins && !y.isEmpty then none else some (bit,o.reverse)
    | 1 => loop P coins t (jump x.head?) x.tail y a b o
    | 2 => if coins && y.isEmpty then none else loop P coins t (jump y.head?) x y.tail a b o
    | 3 => go x y (bit::a) b o
    | 4 => loop P coins t (jump a.head?) x y a.tail b o
    | 5 => go x y a (bit::b) o
    | 6 => loop P coins t (jump b.head?) x y a b.tail o
    | _ => go x y a b (bit::o) := by rfl

variable {k : ℕ} {P : Code k} {coins : Bool} {n : ℕ} {w : Bits}
  {t T t₁ t₂ : ℕ} {r r₁ r₂ : Bool × Bits}

@[simp] theorem loop_zero (P : Code k) (coins : Bool) (pc : Fin (k+1)) (x y a b o : Bits) :
    loop P coins 0 pc x y a b o = none := rfl

@[simp] theorem run_zero (k : ℕ) (P : Code k) (coins : Bool) (n : ℕ) (w : Bits) :
    run k P coins n w 0 = none := rfl

/-- 对所有中间状态同时归纳。两次运行的首条指令和读到的位完全相同。 -/
theorem loop_mono {pc : Fin (k+1)} {x y a b o : Bits}
    (h : loop P coins t pc x y a b o = some r) (ht : t ≤ T) :
    loop P coins T pc x y a b o = some r := by
  induction t generalizing T pc x y a b o with
  | zero => contradiction
  | succ t ih =>
    cases T with
    | zero => omega
    | succ T =>
      have le := Nat.le_of_succ_le_succ ht
      obtain ⟨op, bit, jump, he⟩ : ∃ op bit jump, P pc = (op, bit, jump) := ⟨_, _, _, rfl⟩
      rw [loop_step, he] at h ⊢
      fin_cases op
      · exact h
      · exact ih h le
      · by_cases hy : (coins && y.isEmpty) = true
        · simp [hy] at h
        · simp only [hy] at h ⊢
          exact ih h le
      all_goals exact ih h le

theorem run_mono (h : run k P coins n w t = some r) (ht : t ≤ T) :
    run k P coins n w T = some r :=
  loop_mono h ht

theorem run_unique (h₁ : run k P coins n w t₁ = some r₁)
    (h₂ : run k P coins n w t₂ = some r₂) : r₁ = r₂ :=
  Option.some.inj ((run_mono h₁ (le_max_left t₁ t₂)).symm.trans
    (run_mono h₂ (le_max_right t₁ t₂)))

/-- 对停机输入取首次返回任意结果的步数，未停机时约定为零。定义不依赖给定上界。 -/
noncomputable def firstTime (P : Code k) (coins : Bool) (n : ℕ) (w : Bits) : ℕ := by
  classical
  exact if h : ∃ t r, run k P coins n w t = some r then Nat.find h else 0

theorem firstTime_spec (h : run k P coins n w T = some r) :
    let t := firstTime P coins n w
    0 < t ∧ t ≤ T ∧ run k P coins n w t = some r ∧
      run k P coins n w (t - 1) = none ∧ ∀ s < t, run k P coins n w s = none := by
  classical
  have ex : ∃ t r, run k P coins n w t = some r := ⟨T, r, h⟩
  unfold firstTime
  rw [dite_eq_left ex]
  obtain ⟨u, hu⟩ := Nat.find_spec ex
  have pos : 0 < Nat.find ex := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, run_zero] at hu
    contradiction
  have early : ∀ s < Nat.find ex, run k P coins n w s = none := by
    intro s hs
    cases he : run k P coins n w s with
    | none => rfl
    | some v => exact (Nat.find_min ex hs ⟨v, he⟩).elim
  exact ⟨pos, Nat.find_min' ex ⟨r, h⟩, hu.trans (congrArg some (run_unique hu h)),
    early _ (by omega), early⟩

theorem exists_first_halt (h : run k P coins n w T = some r) :
    ∃ t : ℕ, 0 < t ∧ t ≤ T ∧ run k P coins n w t = some r ∧
      run k P coins n w (t - 1) = none ∧ ∀ s < t, run k P coins n w s = none :=
  ⟨firstTime P coins n w, firstTime_spec h⟩

/-- 冻结命题只检查前一步。若更早已返回结果，单调性会把该结果延续到前一步。 -/
theorem run_none_before (prev : run k P coins n w (t - 1) = none) {s : ℕ} (hs : s < t) :
    run k P coins n w s = none := by
  cases he : run k P coins n w s with
  | none => rfl
  | some v =>
    have hv := run_mono he (show s ≤ t - 1 by omega)
    rw [prev] at hv
    contradiction

theorem first_halt_unique
    (h₁ : run k P coins n w t₁ = some r₁) (p₁ : run k P coins n w (t₁ - 1) = none)
    (h₂ : run k P coins n w t₂ = some r₂) (p₂ : run k P coins n w (t₂ - 1) = none) :
    t₁ = t₂ ∧ r₁ = r₂ := by
  refine ⟨?_, run_unique h₁ h₂⟩
  rcases lt_trichotomy t₁ t₂ with lt | eq | gt
  · rw [run_none_before p₂ lt] at h₁
    contradiction
  · exact eq
  · rw [run_none_before p₁ gt] at h₂
    contradiction

/-- 指标可同时决定机器、运行模式和输入。只在指定域内要求停机。 -/
theorem extract_first_times {ι : Sort*} (D : ι → Prop)
    {K : ι → ℕ} (program : ∀ i, Code (K i)) (mode : ι → Bool)
    (input bound : ι → ℕ) (tape : ι → Bits) (out : ι → Bool × Bits)
    (halts : ∀ i, D i →
      run (K i) (program i) (mode i) (input i) (tape i) (bound i) = some (out i)) :
    ∃ time : ι → ℕ, ∀ i, D i →
      0 < time i ∧ time i ≤ bound i ∧
      run (K i) (program i) (mode i) (input i) (tape i) (time i) = some (out i) ∧
      run (K i) (program i) (mode i) (input i) (tape i) (time i - 1) = none ∧
      ∀ s < time i, run (K i) (program i) (mode i) (input i) (tape i) s = none :=
  ⟨fun i => firstTime (program i) (mode i) (input i) (tape i),
    fun i hi => firstTime_spec (halts i hi)⟩

/-- 不要求生成器在叶集之外停机。第一个结论可直接填入母题的叶子条件。 -/
theorem exists_generator_times (gen : Code k) (Z : ℕ → Finset Bits)
    (out : ℕ → Bits → Bool × Bits) (bound : ℕ → Bits → ℕ)
    (halts : ∀ n, ∀ z ∈ Z n, run k gen true n z (bound n z) = some (out n z)) :
    ∃ g : ℕ → Bits → ℕ,
      (∀ n, ∀ z ∈ Z n, run k gen true n z (g n z) = some (out n z) ∧
        run k gen true n z (g n z - 1) = none) ∧
      ∀ n, ∀ z ∈ Z n, g n z ≤ bound n z := by
  obtain ⟨time, spec⟩ := extract_first_times (fun i : ℕ × Bits => i.2 ∈ Z i.1)
    (fun _ => gen) (fun _ => true) Prod.fst (Function.uncurry bound) Prod.snd
    (Function.uncurry out) (fun i hi => halts i.1 i.2 hi)
  refine ⟨Function.curry time, ?_, fun n z hz => (spec (n, z) hz).2.1⟩
  intro n z hz
  have h := (spec (n, z) hz).2.2
  exact ⟨h.1, h.2.1⟩

/-- 核验器的停机条件覆盖所有证书，包括超出长度预算的证书。 -/
theorem exists_verifier_times (ver : Code k) (ans : ℕ → Bits → Bool × Bits)
    (bound : ℕ → Bits → ℕ)
    (halts : ∀ n c, run k ver false n c (bound n c) = some (ans n c)) :
    ∃ v : ℕ → Bits → ℕ,
      (∀ n c, run k ver false n c (v n c) = some (ans n c) ∧
        run k ver false n c (v n c - 1) = none) ∧
      ∀ n c, v n c ≤ bound n c := by
  obtain ⟨time, spec⟩ := extract_first_times (fun _ : ℕ × Bits => True)
    (fun _ => ver) (fun _ => false) Prod.fst (Function.uncurry bound) Prod.snd
    (Function.uncurry ans) (fun i _ => halts i.1 i.2)
  refine ⟨Function.curry time, ?_, fun n c => (spec (n, c) trivial).2.1⟩
  intro n c
  have h := (spec (n, c) trivial).2.2
  exact ⟨h.1, h.2.1⟩

end BitRace
