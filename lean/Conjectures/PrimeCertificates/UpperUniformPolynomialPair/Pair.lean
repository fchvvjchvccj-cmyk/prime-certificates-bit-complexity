import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Machine
import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Criterion

namespace UniformPair

variable {σ : Type}

/-- 入口、长度检查、拒绝、原指令以及空操作的第二步。 -/
abbrev Addr (σ : Type) := Option (Option (Option (σ ⊕ σ)))

def second : Addr σ := some none
def reject : Addr σ := some (some none)
def active (s : σ) : Addr σ := some (some (some (.inl s)))
def bounce (s : σ) : Addr σ := some (some (some (.inr s)))

def instruction (P : σ → Cmd σ) (start : σ) (gen : Bool) :
    Addr σ → Fin 8 × Bool × (Option Bool → Addr σ)
  | none => if gen then (7,false,fun _ => active start)
            else (2,false,fun v => if v = some false then second else reject)
  | some none => (2,false,fun v => if v = none then active start else reject)
  | some (some none) => (0,false,fun _ => reject)
  | some (some (some (.inr s))) => (4,false,fun _ => active s)
  | some (some (some (.inl s))) =>
    match P s with
    | .stop v => (0,v,fun _ => reject)
    | .read j => (1,false,fun v => active (j v))
    | .putA v q => (3,v,fun _ => active q)
    | .getA j => (4,false,fun v => active (j v))
    | .putB v q => (5,v,fun _ => active q)
    | .getB j => (6,false,fun v => active (j v))
    | .skip q => (3,false,fun _ => bounce q)

variable {k : ℕ} (e : Addr σ ≃ Fin (k+1)) (P : σ → Cmd σ) (q : σ)

def compile (gen : Bool) : Code k := fun i =>
  let ins := instruction P q gen (e.symm i)
  (ins.1, ins.2.1, fun v => e (ins.2.2 v))

theorem compile_at (gen : Bool) (s : Addr σ) :
    compile e P q gen (e s) =
      let ins := instruction P q gen s
      (ins.1, ins.2.1, fun v => e (ins.2.2 v)) := by
  simp [compile]

/-- 对每个判定步允许至多两个目标步，空操作的压栈和弹栈不改变原内容。 -/
theorem simulate (gen : Bool) (t : ℕ) (s : σ) (x a b o : Bits) (v : Bool)
    (he : eval P t s x a b = some v) (u : ℕ) (hu : 2*t ≤ u) :
    loop (compile e P q gen) gen u (e (active s)) x [] a b o = some (v,o.reverse) := by
  induction t generalizing s x a b u with
  | zero => simp [eval] at he
  | succ t ih =>
    obtain _ | _ | u := u
    · omega
    · omega
    rw [eval] at he
    rw [loop_step, compile_at, active, instruction]
    cases h : P s <;> rw [h] at he
    · simp only [Option.some.injEq] at he
      subst v
      cases gen <;> rfl
    · exact ih _ _ _ _ he (u+1) (by omega)
    · exact ih _ _ _ _ he (u+1) (by omega)
    · exact ih _ _ _ _ he (u+1) (by omega)
    · exact ih _ _ _ _ he (u+1) (by omega)
    · exact ih _ _ _ _ he (u+1) (by omega)
    · rename_i s'
      change loop _ gen (u+1) (e (bounce s')) x [] (false::a) b o = _
      rw [loop_step, compile_at, bounce, instruction]
      exact ih _ _ _ _ he u (by omega)

theorem generate (h0 : e none = 0) {t u : ℕ} {n : ℕ} {v : Bool}
    (he : eval P t q n.bits [] [] = some v) (hu : 2*t + 3 ≤ u) :
    run k (compile e P q true) true n [] u = some (v,[false]) := by
  cases u with
  | zero => omega
  | succ u =>
    unfold run
    rw [← h0, loop_step, compile_at, instruction]
    exact simulate e P q true t q _ _ _ [false] v he u (by omega)

theorem verify (h0 : e none = 0) {t u : ℕ} {n : ℕ} {v : Bool}
    (he : eval P t q n.bits [] [] = some v) (hu : 2*t + 3 ≤ u) (w : Bits) :
    run k (compile e P q false) false n w u =
      some ((if w = [false] then v else false),[]) := by
  obtain _ | _ | _ | u := u
  · omega
  · omega
  · omega
  unfold run
  rw [← h0]
  have no (w : Bits) (i : ℕ) :
      loop (compile e P q false) false (i+1) (e reject) n.bits w [] [] [] =
        some (false,[]) := by rw [loop_step, compile_at, reject, instruction]; rfl
  rw [loop_step, compile_at, instruction]
  cases w with
  | nil => exact no [] (u+1)
  | cons b w =>
    cases b with
    | true => exact no w (u+1)
    | false =>
      change loop _ false (u+2) (e second) n.bits w [] [] [] = _
      rw [loop_step, compile_at, second, instruction]
      cases w with
      | nil => exact simulate e P q false t q _ _ _ [] v he (u+1) (by omega)
      | cons c w => exact no w u

theorem sufficient : Decides primeFlag → Target := by
  classical
  rintro ⟨S, inst, M, start, C, d, hc, hm⟩
  let l := Fintype.card S * 2 + 2
  let f : Addr S ≃ Fin (l+1) := Fintype.equivFinOfCardEq (by simp [Addr, l]; omega)
  let g := f.trans (Equiv.swap (f none) 0)
  have hg : g none = 0 := by simp [g]
  refine ⟨l, l, 2*C+3, d, compile g M start true, compile g M start false, by omega, ?_⟩
  intro n
  have hu : 2*(C*(n.size+1)^d) + 3 ≤ (2*C+3)*(n.size+1)^d := by
    rw [add_mul, mul_assoc]
    have : 0 < (n.size+1)^d := by positivity
    omega
  have len : 0 < [false].length ∧ [false].length ≤ budget n.size := by
    simp only [budget, List.length_cons, List.length_nil]
    omega
  constructor
  · refine ⟨[false], generate g M start hg (hm n) hu, ?_⟩
    intro hp
    refine ⟨len.1, len.2, [], ?_⟩
    have hy := verify g M start hg (hm n) hu [false]
    simp only [primeFlag, ite_true, decide_eq_true hp] at hy
    exact hy
  · intro w
    refine ⟨_, _, verify g M start hg (hm n) hu w, ?_⟩
    split
    · rename_i hw
      subst w
      exact fun hp => ⟨of_decide_eq_true hp, len⟩
    · simp

theorem target_iff : Target ↔ Decides primeFlag := ⟨necessary, sufficient⟩

theorem target_iff_test : Target ↔ Decides (fun n => by
    classical
    exact decide (Single.Test n)) := by
  classical
  have eq : primeFlag = (fun n => decide (Single.Test n)) := by
    funext n
    simp [primeFlag, Single.test_iff]
  rw [target_iff, eq]

end UniformPair
