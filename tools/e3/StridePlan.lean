import tools.e3.StrideTest

/-! 路径只计算真实执行的往返。遇到不相同的低位立即退出。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}

def ballot (f : Bool) (xs : Rows) := choice f (lens xs) (marks xs)

inductive Path : Bool → Rows → Bool → ℕ → Prop
  | stop {f xs y} (h : (ballot f xs).2 = some y) : Path f xs y 1
  | next {f xs y j} (h : (ballot f xs).2 = none)
      (rest : Path (ballot f xs).1 (reduce 0 xs) y j) : Path f xs y (j+1)

theorem path_exists (d : ℕ) (xs : Rows) (flag : Bool) (nz : xs ≠ [])
    (room : ∀ a ∈ lens xs, a < Rad^(d+1)) :
    ∃ y j, Path flag xs y j ∧ 0 < j ∧ j ≤ d+1 ∧
      (y = true ↔ valid flag (lens xs) (marks xs)) := by
  induction d generalizing xs flag with
  | _ =>
    have spec :
        match (ballot flag xs).2 with
        | some y => y = true ↔ valid flag (lens xs) (marks xs)
        | none => (∃ a ∈ lens xs, Rad ≤ a) ∧
            (valid (ballot flag xs).1 (lens (reduce 0 xs)) (marks (reduce 0 xs)) ↔
              valid flag (lens xs) (marks xs)) := by
      rw [(reduce_info xs 0).2.2,reduce_marks]
      cases xs with
      | nil => contradiction
      | cons row ys => exact verdict flag (weigh row.1) (lens ys) (marks (row::ys))
    cases h : (ballot flag xs).2 with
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
        obtain ⟨y,j,path,pos,le,eq⟩ := ih _ (ballot flag xs).1 ne less
        exact ⟨y,j+1,.next h path,by omega,by omega,eq.trans iff⟩

def erase (cs : List (Column 2)) := cs.map (fun c => col c.val.head! true)

theorem erase_reduce (t : ℕ) (xs : Rows) :
    erase (tape (reduce t xs)) = erase (tape xs) := by
  induction xs generalizing t with
  | nil => rfl
  | cons row ys ih =>
    obtain ⟨w,v⟩ := row
    have row_eq (w : Bits) (v : Bool) :
        erase (data (w,v)) = List.replicate w.length (col false true) ++ [col true true] := by
      induction w with
      | nil => rfl
      | cons a w ih =>
        rw [List.length_cons,List.replicate_succ,List.cons_append,← ih]
        rfl
    have ap (row : Row) (xs : Rows) :
        erase (tape (row::xs)) = erase (data row) ++ erase (tape xs) := by
      simp [erase,tape]
    rw [reduce,ap,ap,ih,row_eq,row_eq,(thin_size w 0).1]

theorem clean_size (j : ℕ) (xs : Rows) :
    let ys := (reduce 0)^[j] xs
    (tape ys).length = (tape xs).length ∧ erase (tape ys) = erase (tape xs) := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(reduce_info _ 0).1.trans ih.1,(erase_reduce ..).trans ih.2⟩

end BitRace.Replay.Composite.Stride
