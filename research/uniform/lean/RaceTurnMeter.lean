import RaceTurnMass

/-! 每个实际指令至多使一侧计数器增加。各栈两次被选中之间的费用分别累计。 -/
namespace BitRace.PlusTrace.Turn
open Step Replay

def side (d : Bool) (s : Pair) : Bits := if d then s.2 else s.1

def fee (d : Bool) (u v : Pair) : ℕ := if side d u=side d v then 0 else 1

def spent (f : ℕ → Pair) (d : Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => spent f d i+fee d (f i) (f (i+1))

theorem mono (f : ℕ → Pair) (d : Bool) : Monotone (spent f d) :=
  monotone_nat_of_le_succ fun i => by rw [spent];omega

theorem price {u v : Pair} (h : Move u v) : fee false u v + fee true u v ≤ 1 := by
  cases h <;> simp only [fee,side,ite_false,ite_true,Bool.false_eq_true] <;>
    first | decide | split <;> decide

def Link (x y : Bits) (n : ℕ) : Prop :=
  ∃ a b w : Bits, x=a++w ∧ y=b++w ∧ a.length+b.length≤n

theorem pushed {x y : Bits} {n : ℕ} (h : Link x y n) (d : Bool) :
    Link x (d::y) (n+1) := by
  obtain ⟨a,b,w,rfl,rfl,hh⟩ := h
  exact ⟨a,d::b,w,rfl,rfl,by simp;omega⟩

theorem popped {x y : Bits} {n : ℕ} {d : Bool} (h : Link x (d::y) n) :
    Link x y (n+1) := by
  obtain ⟨a,b,w,rfl,he,hh⟩ := h
  cases b with
  | nil =>
    simp only [List.nil_append] at he
    subst w
    exact ⟨a++[d],[],y,by simp,rfl,by simp at *;omega⟩
  | cons =>
    simp only [List.cons_append,List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact ⟨a,_,w,rfl,rfl,by simp at *;omega⟩

theorem extend {x : Bits} {n : ℕ} {d : Bool} {u v : Pair} (hm : Move u v)
    (h : Link x (side d u) n) : Link x (side d v) (n+fee d u v) := by
  have ne (a : Bits) (b : Bool) : a≠b::a := fun he => by
    have := congrArg List.length he
    simp at this
  have ne' (a : Bits) (b : Bool) := (ne a b).symm
  cases d <;> cases hm <;>
    simp only [fee,side,Bool.false_eq_true,ite_false,ite_true,ne,ne',Nat.add_zero] at * <;>
    first | exact h | exact pushed h _ | exact popped h

variable {S : Type} (P : Plan S) (p : ℕ) (z : Bits)

theorem bill (i : ℕ) :
    spent (track P p z) false i + spent (track P p z) true i ≤ i := by
  induction i with
  | zero => simp [spent]
  | succ i ih =>
    have h : Move (track P p z i) (track P p z (i+1)) := move _ _ _ _ _ _ _
    have := price h
    rw [spent,spent]
    omega

theorem link (d : Bool) {i j : ℕ} (h : i ≤ j) :
    Link (side d (track P p z i)) (side d (track P p z j))
      (spent (track P p z) d j-spent (track P p z) d i) := by
  induction j,h using Nat.le_induction with
  | base => exact ⟨[],[],_,rfl,rfl,Nat.zero_le _⟩
  | succ j hj ih =>
    have := mono (track P p z) d hj
    rw [spent,show ∀ x : ℕ, spent (track P p z) d j+x-spent (track P p z) d i =
      spent (track P p z) d j-spent (track P p z) d i+x from fun x => by omega]
    exact extend (move _ _ _ _ _ _ _) ih

end BitRace.PlusTrace.Turn
