import LucasBitCapacity

/-! 每次进入高侧重新选择保护深度，老副栈只传本次实际弹出的前缀。 -/
namespace BitRace.Replay.LucasBit
variable {S : Type} (P : S → Cmd S) (h : ℕ)

def depth : ℕ → State S → ℕ
  | 0, u => u.b.length
  | k+1, u => if (next P u).a.length ≤ h then
      min u.b.length (depth k (next P u)) else u.b.length

theorem depth_le (k : ℕ) (u : State S) : depth P h k u ≤ u.b.length := by
  cases k with
  | zero => exact le_rfl
  | succ k => rw [depth];split <;> simp

/-- 高侧行程内有一刻实际达到这个深度。 -/
theorem attained (k : ℕ) (u : State S) (high : u.a.length ≤ h) :
    ∃ i ≤ k, ((next P)^[i] u).b.length = depth P h k u ∧
      ∀ j ≤ i, ((next P)^[j] u).a.length ≤ h := by
  induction k generalizing u with
  | zero => exact ⟨0,le_rfl,rfl,by simpa using high⟩
  | succ k ih =>
    by_cases e : depth P h (k+1) u = u.b.length
    · exact ⟨0,Nat.zero_le _,e.symm,by simpa using high⟩
    rw [depth] at e ⊢
    split at e
    next hi =>
      rw [ite_eq_left hi,min_eq_right (le_of_not_ge (fun a => e (min_eq_left a)))]
      obtain ⟨i,b,d,hij⟩ := ih (next P u) hi
      refine ⟨i+1,by omega,d,?_⟩
      rintro (_|j) hj
      · exact high
      · exact hij j (by omega)
    next => exact (e rfl).elim

def compact (f : ℕ) : ℕ → State S → Tape S
  | 0, _ => []
  | k+1, u =>
    let g := if u.a.length ≤ h then f else depth P h k (next P u)
    msg P h g u ++ compact g k (next P u)

theorem travel (k : ℕ) (u : State S) (f : ℕ)
    (bound : u.a.length ≤ h → f ≤ depth P h k u)
    (exit : h < ((next P)^[k] u).a.length) :
    Shows P h (view h f u)
      (((next P)^[k] u).a.drop (((next P)^[k] u).a.length-h),none) (compact P h f k u) := by
  induction k generalizing u f with
  | zero =>
    intro r
    simp only [Function.iterate_zero_apply] at exit
    exact ⟨0,by simp [view,not_le.mpr exit,compact]⟩
  | succ k ih =>
    let g := if u.a.length ≤ h then f else depth P h k (next P u)
    have eq : view h f u = view h g u := by
      by_cases hi : u.a.length ≤ h <;> simp [view,g,hi]
    have now : Safe h g u := by
      intro hi
      rw [show g = f from ite_eq_left hi]
      exact (bound hi).trans (depth_le P h _ _)
    have later : (next P u).a.length ≤ h → g ≤ depth P h k (next P u) := by
      intro hi
      unfold g
      split
      next hx =>
        have e := bound hx
        rw [depth,ite_eq_left hi] at e
        exact le_trans e (min_le_right _ _)
      next => exact le_rfl
    intro r
    obtain ⟨i,fi⟩ := one P h g u now (fun a => (later a).trans (depth_le P h _ _))
      (compact P h g k (next P u) ++ r)
    obtain ⟨j,fj⟩ := ih (next P u) g later exit r
    refine ⟨j+i,?_⟩
    rw [eq,compact,List.append_assoc,Function.iterate_add_apply]
    exact (congrArg ((step P h)^[j]) fi).trans fj

theorem compactWindow {s : S} {x a b z : Bits} {t : Tree} (ok : Runs P s x a b t)
    (leaf : z ∈ t.leaves) (start len : ℕ) (fit : start+len ≤ t.time z-1)
    (u : State S) (atStart : u = (next P)^[start] ⟨s,a,b,x,z⟩)
    (low : h < u.a.length) (exit : h < ((next P)^[len] u).a.length) :
    decode P h (u.a.drop (u.a.length-h)) (compact P h 0 len u) =
      ((next P)^[len] u).a.drop (((next P)^[len] u).a.length-h) ∧
    ∃ k, len+k = t.time z-1-start ∧
      P ((next P)^[k] ((next P)^[len] u)).pc = .halt (t.accept z) := by
  have hr := travel P h len u 0 (fun _ => Nat.zero_le _) exit
  rw [view,ite_eq_right (not_le.mpr low)] at hr
  refine ⟨?_,(window P h 0 ok leaf start len fit u atStart low exit
    (fun _ _ _ => Nat.zero_le _)).2⟩
  unfold decode
  split
  next e => exact unique P h e.choose_spec hr
  next e => exact (e ⟨_,hr⟩).elim

end BitRace.Replay.LucasBit
