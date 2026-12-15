import LucasReturn
import BitRace.Replay.FrameDigest

/-! 从窄帧抽出模数，检查长度及有限观察结果，再由高到低写宽帧。
    检查失败时无需恢复，成功时保持输入尾和两栈底。 -/
namespace BitRace.EF.Criterion.LucasLoad

open BitRace.Replay Sweep
open LucasReturn (Index ix Pos)
variable {I K W D H : ℕ} {Q S : Type} {u a b : Bits} {tree : Tree}

structure Spec (Q : Type) (I K W D H : ℕ) where
  digit : Column I → Column K
  start : Q
  step : Q → Column I → Q
  valid : Q → Bool
  low : Q → ℕ → Column K → Column W
  high : Q → List (Column W)
  bound : ∀ q, (high q).length ≤ H

abbrev Count (Q : Type) (D : ℕ) := Q × Index (D+1)
abbrev Out (Q : Type) (I K D : ℕ) := LucasMove.Cursor (Count Q D) I K
abbrev Fill (Q : Type) (W H : ℕ) := Q × Index ((W+1)*H+1)
abbrev Addr (Q S : Type) (I K W D H : ℕ) :=
  (Out Q I K D ⊕ (Fill Q W H ⊕ (Pos Q D K W ⊕ Unit))) ⊕ S

theorem finite [Fintype Q] [Fintype S] : Nonempty (Fintype (Addr Q S I K W D H)) :=
  ⟨inferInstance⟩

variable (p : Spec Q I K W D H) (go : Q → S) (L : S → Cmd S)

def count (s : Count Q D) (c : Column I) : Count Q D :=
  (p.step s.1 c,ix (D+1) (s.2.val+1))

def key (l : List (Column I)) := l.foldl p.step p.start

def entry (S : Type) : Addr Q S I K W D H :=
  .inl (.inl (.begin (p.start,ix (D+1) 0)))

def back (r : Pos Q D K W) : Addr Q S I K W D H := .inl (.inr (.inr (.inl r)))

def cursor (q : Q) (i : Index ((W+1)*H+1)) : Addr Q S I K W D H :=
  if i.val = 0 then back (.check (q,ix D D)) else .inl (.inr (.inl (q,i)))

def reject (Q S : Type) (I K W D H : ℕ) : Addr Q S I K W D H := .inl (.inr (.inr (.inr ())))

def top (q : Q) := stack (p.high q) []

def choose (S : Type) (s : Count Q D) : Addr Q S I K W D H :=
  if s.2.val = D ∧ p.valid s.1 = true then cursor s.1 (ix _ (top p s.1).length)
  else reject Q S I K W D H

def program : Addr Q S I K W D H → Cmd (Addr Q S I K W D H)
  | .inl (.inl c) => LucasMove.code false p.digit (count p) (fun s => .inl (.inl s)) (choose p S) c
  | .inl (.inr (.inl (q,i))) =>
    .putA ((top p q)[i.val-1]?.getD false) (cursor q (ix _ (i.val-1)))
  | .inl (.inr (.inr (.inl c))) => LucasReturn.code p.low back (Sum.inr ∘ go) c
  | .inl (.inr (.inr (.inr _))) => .halt false
  | .inr s => BitRace.Frame.Watch.lift (L s)

private theorem resume {s : S} (r : Runs L s u a b tree) :
    Runs (program p go L) (.inr s) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [program,h];rfl)
  | read h _ ih => exact .read (by rw [program,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [program,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [program,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [program,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [program,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [program,h];rfl) ih

private theorem counted (l : List (Column I)) :
    l.foldl (count p) (p.start,ix _ 0) = (key p l,ix (D+1) l.length) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l c ih =>
    rw [List.foldl_append,ih]
    simp only [key,List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,count,ix]
    congr 2
    omega

private theorem outward (l : List (Column I))
    (r : Runs (program p go L) (choose p S (key p l,ix (D+1) l.length)) u a
      (stack (Sweep.flip (l.map p.digit)) b) tree) :
    Runs (program p go L) (entry p S) u (stack l a) b
      (timed (LucasMove.price I K l.length) tree) := by
  rw [← counted] at r
  exact LucasMove.move (dir := false) (f := p.digit) (observe := count p)
    (addr := fun s => .inl (.inl s)) (exit := choose p S) (P := program p go L)
    (u := u) (a := a) (b := b) (tree := tree) (fun _ => rfl) (p.start,ix _ 0) l r

theorem stopped (l : List (Column I)) (bad : l.length ≠ D ∨ p.valid (key p l) = false) :
    Runs (program p go L) (entry p S) u (stack l a) b
      (timed (LucasMove.price I K l.length) (.halt false)) := by
  apply outward
  rw [choose,ite_eq_right (by
    simp only [ix]
    rintro ⟨h,e⟩
    rcases bad with z|z
    · omega
    · simp [z] at e)]
  exact .halt rfl

def output (l : List (Column I)) :=
  (l.map p.digit).mapIdx (p.low (key p l)) ++ p.high (key p l)

def price (I K W D J : ℕ) := LucasMove.price I K D + ((W+1)*J+1 + ((K+W+2)*D+1))

theorem passed (l : List (Column I)) (hl : l.length = D) (ok : p.valid (key p l) = true)
    (r : Runs L (go (key p l)) u (stack (output p l) a) b tree) :
    Runs (program p go L) (entry p S) u (stack l a) b
      (timed (price I K W D (p.high (key p l)).length) tree) := by
  let q := key p l
  have size : (top p q).length = (W+1)*(p.high q).length+1 := by
    simp [top,stack,layout_length]
  have bound : (top p q).length ≤ (W+1)*H+1 := by rw [size];gcongr;exact p.bound q
  rw [price,timed_add]
  conv => rhs; arg 1; rw [← hl]
  apply outward
  rw [choose,ite_eq_left (by simp [hl,ix,ok])]
  rw [← size,timed_add]
  apply LucasReturn.prepend (fun i => cursor (S := S) (D := D) (K := K) (I := I)
    (W := W) (H := H) q i) (top p q)
  · intro i hi
    have z : (ix ((W+1)*H+1) (i+1)).val = i+1 := min_eq_left (by omega)
    rw [cursor,ite_eq_right (by rw [z];omega),program,z,Nat.add_sub_cancel]
  · have z : (l.map p.digit).length = D := by simp [hl]
    rw [cursor,ite_eq_left (by simp [ix])]
    have aux := LucasReturn.loop (P := program p go L) (addr := back) (exit := Sum.inr ∘ go)
      (f := p.low) (u := u) (a := top p q ++ a) (b := b) (tree := tree) (fun _ => rfl)
      q (l.map p.digit) z.le
    rw [z] at aux
    apply aux
    apply resume
    simpa only [output,top,q,stack,layout_append,List.append_assoc,List.cons_append,
      List.nil_append] using r

end BitRace.EF.Criterion.LucasLoad
