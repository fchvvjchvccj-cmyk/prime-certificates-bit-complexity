import LucasExcursion

/-! 在同一固定切口按真实弹出计费。区间拼接不会二次收费。 -/
namespace BitRace.Replay.LucasBit
variable {S : Type} (P : S → Cmd S) (h : ℕ)

def oldBits : Tape S → ℕ
  | [] => 0
  | .enter _ b :: t => b.length + oldBits t
  | .external _ :: t => oldBits t

def paid : ℕ → State S → ℕ
  | 0, _ => 0
  | k+1, u => (u.b.length-(next P u).b.length)+paid k (next P u)

def reserve (k : ℕ) (u : State S) :=
  if u.a.length ≤ h then u.b.length-depth P h k u else 0

theorem debit (k : ℕ) (u : State S) (f : ℕ) :
    oldBits (compact P h f k u) + reserve P h k u ≤ paid P k u := by
  induction k generalizing u f with
  | zero => simp [compact,oldBits,reserve,depth,paid]
  | succ k ih =>
    let g := if u.a.length ≤ h then f else depth P h k (next P u)
    have lower := ih (next P u) g
    unfold reserve at lower ⊢
    rw [compact,paid,depth]
    change oldBits (msg P h g u ++ compact P h g k (next P u)) + _ ≤ _
    by_cases hi : u.a.length ≤ h
    · have no : oldBits (msg P h g u ++ compact P h g k (next P u)) =
          oldBits (compact P h g k (next P u)) := by
        cases e : P u.pc <;> simp [msg,hi,e,oldBits]
      rw [no,ite_eq_left hi]
      split at lower <;> rename_i e <;> simp [e] <;> omega
    · by_cases hn : (next P u).a.length ≤ h
      · have same : (next P u).b.length = u.b.length := by
          cases e : P u.pc <;> simp [next,e] at hn ⊢ <;> omega
        rw [ite_eq_left hn,same] at lower
        simp only [msg,ite_eq_right hi,ite_eq_left hn,List.cons_append,List.nil_append,
          oldBits,List.length_take,add_zero]
        unfold g at *
        rw [ite_eq_right hi] at *
        omega
      · simp [msg,hi,hn] at lower ⊢
        omega

theorem appendPaid (a b : ℕ) (u : State S) :
    paid P (a+b) u = paid P a u + paid P b ((next P)^[a] u) := by
  induction a generalizing u with
  | zero => simp [paid]
  | succ a ih =>
    rw [Nat.succ_add,paid,paid,ih,Function.iterate_succ_apply,add_assoc]

theorem intervals (a b : ℕ) (u : State S) :
    oldBits (compact P h 0 a u) + oldBits (compact P h 0 b ((next P)^[a] u)) ≤
      paid P (a+b) u := by
  rw [appendPaid]
  exact Nat.add_le_add (le_trans (Nat.le_add_right _ _) (debit P h _ _ _))
    (le_trans (Nat.le_add_right _ _) (debit P h _ _ _))

end BitRace.Replay.LucasBit
