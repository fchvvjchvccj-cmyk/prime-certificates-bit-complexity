import RaceStepFamily

/-! 在重放程序上逐条观察两栈。任意区间内未弹出的共同后缀不变。 -/
namespace BitRace.PlusTrace.Step
open Replay

abbrev Pair := Bits × Bits
variable {S : Type}

def viewAt (K : S → Cmd S) : ℕ → S → Bits → Bits → Bits → Bits → Pair
  | 0,_,_,_,a,b => (a,b)
  | i+1,s,x,z,a,b =>
    match K s with
    | .halt _ => (a,b)
    | .read j => viewAt K i (j x.head?) x.tail z a b
    | .toss j => match z with
      | [] => (a,b)
      | d::y => viewAt K i (j d) x y a b
    | .getA j => viewAt K i (j a.head?) x z a.tail b
    | .getB j => viewAt K i (j b.head?) x z a b.tail
    | .putA v q => viewAt K i q x z (v::a) b
    | .putB v q => viewAt K i q x z a (v::b)

def track (P : Plan S) (n : ℕ) (z : Bits) (i : ℕ) :=
  viewAt P.K i P.start n.bits z [] []

inductive Move : Pair → Pair → Prop where
  | same (x : Pair) : Move x x
  | upA (a b : Bits) (d : Bool) : Move (a,b) (d::a,b)
  | upB (a b : Bits) (d : Bool) : Move (a,b) (a,d::b)
  | downA (a b : Bits) (d : Bool) : Move (d::a,b) (a,b)
  | downB (a b : Bits) (d : Bool) : Move (a,d::b) (a,b)

theorem move (K : S → Cmd S) (i : ℕ) (s : S) (x z a b : Bits) :
    Move (viewAt K i s x z a b) (viewAt K (i+1) s x z a b) := by
  induction i generalizing s x z a b with
  | zero =>
    cases h : K s <;> simp only [viewAt,h]
    · exact .same _
    · exact .same _
    · cases z <;> exact .same _
    · exact .upA _ _ _
    · cases a with
      | nil => exact .same _
      | cons => exact .downA _ _ _
    · exact .upB _ _ _
    · cases b with
      | nil => exact .same _
      | cons => exact .downB _ _ _
  | succ i ih =>
    conv => lhs; unfold viewAt
    conv => rhs; unfold viewAt
    cases K s <;> first | exact .same _ | apply ih | cases z <;> first | exact .same _ | apply ih

def Common (u v : Pair) (t : ℕ) : Prop :=
  ∃ a b c d x y : Bits, u=(a++x,b++y) ∧ v=(c++x,d++y) ∧
    a.length+b.length+c.length+d.length ≤ t

theorem Common.next {u v w : Pair} {t : ℕ} (h : Common u v t) (hm : Move v w) :
    Common u w (t+1) := by
  obtain ⟨a,b,c,d,x,y,rfl,hv,ht⟩ := h
  cases hm with
  | same =>
    exact ⟨a,b,c,d,x,y,rfl,hv,by omega⟩
  | upA p q e =>
    cases hv
    exact ⟨a,b,e::c,d,x,y,rfl,rfl,by simp;omega⟩
  | upB p q e =>
    cases hv
    exact ⟨a,b,c,e::d,x,y,rfl,rfl,by simp;omega⟩
  | downA p q e =>
    cases c with
    | nil =>
      simp only [List.nil_append,Prod.mk.injEq] at hv
      obtain ⟨rfl,rfl⟩ := hv
      exact ⟨a++[e],b,[],d,p,y,by simp,rfl,by simp at *;omega⟩
    | cons =>
      simp only [List.cons_append,Prod.mk.injEq,List.cons.injEq] at hv
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hv
      exact ⟨a,b,_,d,x,y,rfl,rfl,by simp at *;omega⟩
  | downB p q e =>
    cases d with
    | nil =>
      simp only [List.nil_append,Prod.mk.injEq] at hv
      obtain ⟨rfl,rfl⟩ := hv
      exact ⟨a,b++[e],c,[],x,q,by simp,rfl,by simp at *;omega⟩
    | cons =>
      simp only [List.cons_append,Prod.mk.injEq,List.cons.injEq] at hv
      obtain ⟨rfl,⟨rfl,rfl⟩⟩ := hv
      exact ⟨a,b,c,_,x,y,rfl,rfl,by simp at *;omega⟩

theorem interval (P : Plan S) (n : ℕ) (z : Bits) (i t : ℕ) :
    Common (track P n z i) (track P n z (i+t)) t := by
  induction t with
  | zero => exact ⟨[],[],[],[],_,_,rfl,rfl,le_rfl⟩
  | succ t ih => exact ih.next (move _ (i+t) _ _ _ _ _)

end BitRace.PlusTrace.Step
