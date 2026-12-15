import LucasSplice

/-! 在检查点只观察仍活着的栈字。逐段宽度一致即可从完整栈恢复各段，
    无须假定各段用时相同，也不需要真实执行一段会恢复原栈的程序。 -/
namespace LucasRayRead
open LucasSplice

variable {I R P A B : Type}

theorem splitAt (a b c d : List A) (size : a.length=c.length)
    (eq : a++b=c++d) : a=c ∧ b=d := by
  have f := congrArg (List.take a.length) eq
  rw [List.take_left,size,List.take_left] at f
  subst c
  exact ⟨rfl,List.append_cancel_left eq⟩

def pack (ids : List I) (read : I → R → List A) (x : I → R) :=
  ids.flatMap fun i => read i (x i)

theorem recover (ids : List I) (read : I → R → List A) (x y : I → R)
    (len : ∀ i, (read i (x i)).length=(read i (y i)).length)
    (eq : pack ids read x=pack ids read y) :
    ∀ i ∈ ids, read i (x i)=read i (y i) := by
  induction ids with
  | nil => simp
  | cons j ids ih =>
    simp only [pack,List.flatMap_cons] at eq
    have u := splitAt _ _ _ _ (len j) eq
    intro i hi
    rcases List.mem_cons.mp hi with h|h
    · subst i;exact u.1
    exact ih u.2 i h

/-- 把每页按未来弹出段号逆序分桶。每个桶仍是原压入顺序。
    只取检查点以前的源段和检查点以后的目的段。 -/
def visible (L : Layout I R P A) (page : P) (future : List I) (_ : I) (row : R) :=
  future.flatMap (L.send page row)

theorem liveRed (L : Layout I R P A) (red : I → Bool) (x y : I → R)
    (hx : Valid L x) (hy : Valid L y)
    (cut : ∀ p i j, red i ≠ red j → L.send p (x i) j = L.send p (y i) j)
    (data : I → R → B) (agree : ∀ i, red i = true → data i (x i)=data i (y i))
    (page : P) (past future : List I)
    (len : ∀ i, (visible L page future i (x i)).length=(visible L page future i (y i)).length)
    (det : ∀ z, Valid L z → (∀ i, data i (z i)=data i (y i)) →
      pack past (visible L page future) z=pack past (visible L page future) y) :
    ∀ i ∈ past, red i=true → visible L page future i (x i)=visible L page future i (y i) := by
  have e := det _ (paste L red x y hx hy cut) (by
    intro i
    unfold mix
    split
    · exact agree i (by assumption)
    · rfl)
  have sizes : ∀ i, (visible L page future i (mix red x y i)).length=
      (visible L page future i (y i)).length := by
    intro i
    unfold mix
    split
    · exact len i
    · rfl
  intro i hi h
  simpa [mix,h] using recover past _ _ _ sizes e i hi

end LucasRayRead
