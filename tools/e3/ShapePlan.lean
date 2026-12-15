import tools.e3.ShapeSpec

/-! 沿用原来的扫描终止条件，仅在控制中增加判定标记。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch
inductive TracePath : State → Rows → Bool → ℕ → Prop
  | stop {f xs y} (h : (rule f xs).2 = some y) : TracePath f xs y 1
  | next {f xs y j} (h : (rule f xs).2 = none)
      (rest : TracePath (rule f xs).1 (reduce 0 xs) y j) : TracePath f xs y (j+1)

theorem find_path (d : ℕ) (xs : Rows) (flag : State) (nz : xs ≠ [])
    (room : ∀ a ∈ lens xs, a < Rad^(d+1)) :
    ∃ y j, TracePath flag xs y j ∧ 0 < j ∧ j ≤ d+1 ∧
      (y = true ↔ goal flag (lens xs) (marks xs)) := by
  induction d generalizing xs flag with
  | _ =>
    have spec :
        match (rule flag xs).2 with
        | some y => y = true ↔ goal flag (lens xs) (marks xs)
        | none => (∃ a ∈ lens xs, Rad ≤ a) ∧
            (goal (rule flag xs).1 (lens (reduce 0 xs)) (marks (reduce 0 xs)) ↔
              goal flag (lens xs) (marks xs)) := by
      rw [(reduce_info xs 0).2.2,reduce_marks]
      cases xs with
      | nil => contradiction
      | cons row ys => exact combined flag (weigh row.1) (lens ys) (marks (row::ys))
    cases h : (rule flag xs).2 with
    | some y =>
      rw [h] at spec
      exact ⟨y,1,.stop h,by decide,by omega,spec⟩
    | none =>
      rw [h] at spec
      simp only at spec
      obtain ⟨⟨a,mem,big⟩,iff⟩ := spec
      first
      | have := room a mem
        rw [pow_one] at this
        exact (big.not_gt this).elim
      | rename_i d ih
        have ne : reduce 0 xs ≠ [] := by
          cases xs with
          | nil => contradiction
          | cons row ys => obtain ⟨w,v⟩ := row;simp [reduce]
        have less (k : ℕ) (hk : k ∈ lens (reduce 0 xs)) : k < Rad^(d+1) := by
          rw [(reduce_info xs 0).2.2] at hk
          obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hk
          rw [Nat.div_lt_iff_lt_mul (by decide),← pow_succ]
          exact room g hg
        obtain ⟨y,j,path,pos,le,eq⟩ := ih _ (rule flag xs).1 ne less
        exact ⟨y,j+1,.next h path,by omega,by omega,eq.trans iff⟩


def origin : State := (false,.first)

def hit (n : ℕ) := ∃ gs, raw gs = n ∧ goal origin gs gs.length

theorem exact_iff (gs : List ℕ) : hit (raw gs) ↔ goal origin gs gs.length := by
  constructor
  · rintro ⟨xs,e,h⟩
    rwa [unique_raw e] at h
  · exact fun h => ⟨gs,rfl,h⟩

theorem sound_hit (big : 1 < n) (h : hit n) : ¬ n.Prime := by
  obtain ⟨gs,rfl,h⟩ := h
  rcases h with old | ⟨g,all,bad⟩
  · exact safe (hit_of_valid old)
  have ne : gs ≠ [] := by intro e;rw [e,raw] at big;omega
  have eq : gs = List.replicate gs.length g := by
    clear ne bad big
    induction gs with
    | nil => rfl
    | cons a l ih =>
      rw [List.length_cons,List.replicate_succ,all a (by simp)]
      exact congrArg _ (ih (fun k hk => all k (by simp [hk])))
  intro hp
  apply bad
  apply possible (List.length_pos_of_ne_nil ne)
  rw [← rep_eq,← eq]
  exact hp

theorem preserves (h : detects n) : hit n := by
  obtain ⟨k,l,hk,hl,rfl⟩ := h
  have e : rep k l = raw (List.replicate (l-1) (k-1)) := by
    rw [rep_eq,Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.sub_add_cancel (by omega : 1 ≤ l)]
  rw [e,exact_iff]
  exact .inl (exact_test.mpr ⟨k,l,hk,hl,e.symm⟩)

theorem pair_iff (hh : 0 < h) : hit (2^h+1) ↔ ¬∃ j : ℕ, h=2^j := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [show 2^(g+1)+1=raw [g] by simp [raw],exact_iff]
  simp [goal,origin,closed,expand,allow,dyad,greater]
  omega

end BitRace.Replay.Composite.ShapeTest
