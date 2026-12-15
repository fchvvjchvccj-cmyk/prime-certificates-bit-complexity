import BitRace.Replay.StretchNarrow

/-! Reverse scans skip only a zero suffix. A visible row switches once and for
all into copy mode. The high marker is not counted twice. -/
namespace BitRace.PowerClass.Stretch.Trim
open Replay

variable {Q S : Type} {m u : ℕ} {F : Rule Q m u} {P : S → Cmd S}
  {ι : PC Q m u → S} {go : Q → S} {q : Q} {x a b : Bits} {tree : Tree}

theorem discard (h : Linked P F ι go) (l : Bits) (len : l.length ≤ u)
    (r : Runs P (ι (.pop q false)) x a b tree) :
    Runs P (ι (skip q ⟨l.length,Nat.lt_succ_of_le len⟩)) x a (l ++ b)
      (timed l.length tree) := by
  induction l with
  | nil =>
    rw [skip,dite_eq_left (by rfl)]
    exact r
  | cons w ws ih =>
    have pos : (w::ws).length ≠ 0 := Nat.succ_ne_zero _
    have cont := ih (by rw [List.length_cons] at len;omega)
    rw [skip,dite_eq_right pos,show timed (w::ws).length tree = .tick (timed ws.length tree) from timed_succ _ _]
    exact .getB (by rw [h,code]) cont

theorem hide (h : Linked P F ι go) (c : Column u)
    (r : Runs P (ι (.pop q false)) x a b tree) :
    Runs P (ι (.pop q false)) x a (stamp (false,c) b) (timed (u+2) tree) := by
  have lt : c.val.reverse.length = u := by rw [List.length_reverse,c.property]
  have eq : (⟨c.val.reverse.length,Nat.lt_succ_of_le (Nat.le_of_eq lt)⟩ : Fin (u+1)) =
      top u := Fin.ext lt
  have drop := discard h c.val.reverse (Nat.le_of_eq lt) r
  rw [eq,lt] at drop
  rw [timed_succ,timed_succ]
  exact .getB (by rw [h,code]) (.getB (by change P (ι (.flag q false)) = _;rw [h,code]) drop)

theorem hidden (h : Linked P F ι go) (rs : List (Row u)) (off : ∀ z ∈ rs, z.1 = false)
    (r : Runs P (ι (.pop q false)) x a b tree) :
    Runs P (ι (.pop q false)) x a (stash rs b) (timed ((u+2)*rs.length) tree) := by
  induction rs generalizing b tree with
  | nil => rw [List.length_nil,Nat.mul_zero];exact r
  | cons z zs ih =>
    rcases z with ⟨flag,c⟩
    have eq : flag = false := off _ (List.mem_cons_self ..)
    subst flag
    rw [stash_cons,List.length_cons,Nat.mul_succ,timed_add]
    exact ih (fun v hv => off _ (List.mem_cons_of_mem _ hv)) (hide h c r)

theorem copyDigits (h : Linked P F ι go) (l : Bits) (len : l.length ≤ u)
    (r : Runs P (ι (.pop q true)) x (true :: (l.reverse ++ a)) b tree) :
    Runs P (ι (.take q ⟨l.length,Nat.lt_succ_of_le len⟩)) x a (l ++ b)
      (timed (2*l.length+1) tree) := by
  induction l generalizing a with
  | nil =>
    rw [timed_succ]
    exact .putA (by rw [h,code];rfl) r
  | cons w ws ih =>
    have pos : (w::ws).length ≠ 0 := Nat.succ_ne_zero _
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    have next := ih (a:=w::a) (by rw [List.length_cons] at len;omega) r
    rw [show 2*(w::ws).length+1=2*ws.length+1+1+1 by rw [List.length_cons,Nat.mul_succ],
      timed_succ,timed_succ]
    exact .getB (by rw [h,code,ite_eq_right pos]) (.putA (by rw [h,code];rfl) next)

theorem visible (h : Linked P F ι go) (z : Row u) (live : Bool)
    (on : (live || z.1) = true)
    (r : Runs P (ι (.pop q true)) x (true :: (z.2.val ++ a)) b tree) :
    Runs P (ι (.pop q live)) x a (stamp z b) (timed (2*u+3) tree) := by
  have lt : z.2.val.reverse.length = u := by rw [List.length_reverse,z.2.property]
  have eq : (⟨z.2.val.reverse.length,Nat.lt_succ_of_le (Nat.le_of_eq lt)⟩ : Fin (u+1)) =
      top u := Fin.ext lt
  have save := copyDigits (q:=q) (a:=a) (b:=b) (x:=x) (tree:=tree)
    h z.2.val.reverse (Nat.le_of_eq lt) (by rw [List.reverse_reverse];exact r)
  rw [eq,lt] at save
  rw [timed_succ]
  have flag : Runs P (ι (.flag q live)) x a (z.1 :: (z.2.val.reverse ++ b))
      (timed (2*u+1+1) tree) := by
    rw [timed_succ]
    refine .getB (by rw [h,code]) ?_
    change Runs P (ι (if live || z.1 then .take q (top u) else skip q (top u))) _ _ _ _
    rw [ite_eq_left on]
    exact save
  exact .getB (by rw [h,code]) flag

end BitRace.PowerClass.Stretch.Trim
