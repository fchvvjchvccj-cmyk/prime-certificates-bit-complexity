import tools.e3.ShapeMode

/-! 新旧判别共用逐轮状态，在同一轮退出。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

theorem extra_stop (q : Mode) (g t : ℕ) (gs : List ℕ)
    (done : (collect fresh (g::gs)).ok = true → (collect fresh (g::gs)).more ≠ true) :
    ((collect fresh (g::gs)).ok && !endMode q (tag g).1 (tag t)) = true ↔
    extra q (g::gs) t := by
  have hd := header g gs
  rw [expand,Bool.and_eq_true,Bool.not_eq_true']
  by_cases ok : (collect fresh (g::gs)).ok = true
  · have small : ∀ a ∈ g::gs, a < Rad := by simpa using mt hd.2.2.mpr (done ok)
    have lo := small g (by simp)
    have all (k : ℕ) (hk : k ∈ gs) : k=g := by
      have := hd.2.1.mp ok k hk
      rwa [Nat.mod_eq_of_lt (small k (by simp [hk])),Nat.mod_eq_of_lt lo] at this
    rw [and_iff_right ok,and_iff_right all,Bool.eq_false_iff]
    exact not_congr (terminal q t lo)
  · have notAll : ¬ ∀ a ∈ gs, a=g :=
      fun all => ok (hd.2.1.mpr fun a ha => by rw [all a ha])
    exact iff_of_false (fun h => ok h.1) (fun h => notAll h.1)

theorem extra_next (q : Mode) (g t : ℕ) (gs : List ℕ)
    (ok : (collect fresh (g::gs)).ok = true)
    (more : (collect fresh (g::gs)).more = true) :
    extra (nextMode q (tag g).1 (tag t)) ((g::gs).map (·/Rad)) (t/Rad) ↔
    extra q (g::gs) t := by
  have hd := header g gs
  have same := hd.2.1.mp ok
  have all : (∀ a ∈ gs, a/Rad = g/Rad) ↔ ∀ a ∈ gs, a=g := by
    constructor
    · intro h a ha
      have := same a ha
      have := h a ha
      unfold Rad at *
      omega
    · intro h a ha;rw [h a ha]
  simp only [List.map_cons,expand,List.forall_mem_map,all]
  by_cases equal : ∀ a ∈ gs, a=g
  · obtain ⟨a,ha,hi⟩ := hd.2.2.mp more
    have e : a=g := by rcases List.mem_cons.mp ha with s|s;exact s;exact equal a s
    subst a
    rw [continue_mode q t hi]
  · simp [equal]

theorem combined (p : State) (g : ℕ) (gs : List ℕ) (t : ℕ) :
    let s := assess p (collect fresh (g::gs),tag 0,tag t)
    match s.2 with
    | some y => (y = true ↔ goal p (g::gs) t)
    | none => (∃ a ∈ g::gs, Rad ≤ a) ∧
        (goal s.1 ((g::gs).map (·/Rad)) (t/Rad) ↔ goal p (g::gs) t) := by
  have old := verdict p.1 g gs t
  have hd := header g gs
  simp only [choice] at old
  simp only [assess,hd.1,Option.getD_some]
  cases e : (vote p.1 (collect fresh (g::gs),tag 0,tag t)).2 with
  | some y =>
    have done : (collect fresh (g::gs)).ok = true → (collect fresh (g::gs)).more ≠ true := by
      intro a b
      simp [vote,a,b] at e
    rw [e] at old
    simp only [Option.map_some,goal,Bool.or_eq_true]
    exact or_congr old (extra_stop _ _ _ _ done)
  | none =>
    have more : (collect fresh (g::gs)).ok = true ∧ (collect fresh (g::gs)).more = true := by
      by_cases a : (collect fresh (g::gs)).ok = true
      · by_cases b : (collect fresh (g::gs)).more = true
        · exact ⟨a,b⟩
        · simp [vote,a,b] at e
      · simp [vote,a] at e
    rw [e] at old
    simp only at old
    exact ⟨old.1,or_congr old.2 (extra_next _ _ _ _ more.1 more.2)⟩

end BitRace.Replay.Composite.ShapeTest
