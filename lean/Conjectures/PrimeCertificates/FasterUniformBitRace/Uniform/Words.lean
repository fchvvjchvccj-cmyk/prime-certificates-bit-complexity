import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Flow

namespace UniformPair.Flow

open Job

def clear (i : ℕ) : Job := .loop i (fun _ => .skip)

theorem clear_ok (w : Bits) (l r : Store) {i : ℕ} (e : l.length = i) :
    Run (clear i) (l ++ w :: r) (l ++ [] :: r) (2*w.length+1) := by
  induction w with
  | nil => exact .done e
  | cons b w ih =>
    apply Run.weaken (Run.more e .skip ih)
    rw [List.length_cons]
    omega

def pull (i : ℕ) : Job := .loop (i+1) (fun b => .put 0 b)

theorem pull_ok (x w : Bits) (l r : Store) {i : ℕ} (e : l.length = i) :
    Run (pull i) (x :: (l ++ w :: r)) ((w.reverse ++ x) :: (l ++ [] :: r)) (2*w.length+1) := by
  induction w generalizing x with
  | nil => exact .done (l := x :: l) (by simp [e])
  | cons b w ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply Run.weaken (Run.more (l := x :: l) (by simp [e])
      (Run.put (l := []) rfl) (ih (b::x)))
    rw [List.length_cons]
    omega

def send (i : ℕ) : Job := .loop 0 (fun b => .put (i+1) b)

theorem send_ok (x w : Bits) (l r : Store) {i : ℕ} (e : l.length = i) :
    Run (send i) (w :: (l ++ x :: r)) ([] :: (l ++ (w.reverse ++ x) :: r)) (2*w.length+1) := by
  induction w generalizing x with
  | nil => exact .done (l := []) rfl
  | cons b w ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply Run.weaken (Run.more (l := []) rfl
      (Run.put (l := w :: l) (by simp [e])) (ih (b::x)))
    rw [List.length_cons]
    omega

def splitTo (i : ℕ) : Job := .loop 0 (fun b => .seq (.put 1 b) (.put (i+2) b))

theorem split_ok (w x : Bits) (l r : Store) {i : ℕ} (e : l.length = i) :
    Run (splitTo i) (w :: x :: (l ++ x :: r))
      ([] :: (w.reverse ++ x) :: (l ++ (w.reverse ++ x) :: r)) (4*w.length+1) := by
  induction w generalizing x with
  | nil => exact .done (l := []) rfl
  | cons b w ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply Run.weaken (Run.more (l := []) rfl
      (Run.seq (Run.put (l := [w]) rfl) (Run.put (l := w :: (b::x) :: l) (by simp [e])))
      (ih (b::x)))
    rw [List.length_cons]
    omega

def dup (i : ℕ) : Job :=
  .seq .new (.seq .new (.seq (pull (i+1)) (.seq (splitTo i) .free)))

theorem dup_ok (w : Bits) (l r : Store) {i : ℕ} (e : l.length = i) :
    Run (dup i) (l ++ w :: r) (w :: (l ++ w :: r)) (6*w.length+9) := by
  have a := pull_ok [] w ([] :: l) r (i := i+1) (by simp [e])
  have b := split_ok w.reverse [] l r e
  simp only [List.cons_append, List.append_nil, List.reverse_reverse, List.length_reverse] at a b
  apply Run.weaken (Run.seq .new (.seq .new (.seq a (.seq b .free))))
  omega

def dropNext : Job :=
  .seq (clear 1) (.seq .new (.seq (pull 0) (.seq (send 1) (.seq .free .free))))

theorem drop_ok (x y : Bits) (r : Store) :
    Run dropNext (x :: y :: r) (x :: r) (4*x.length+2*y.length+11) := by
  have a := pull_ok [] x [] ([] :: r) rfl
  have b := send_ok [] x.reverse [[]] r rfl
  simp only [List.cons_append, List.nil_append, List.append_nil, List.reverse_reverse,
    List.length_reverse, List.length_cons, List.length_nil] at a b
  apply Run.weaken (Run.seq (clear_ok y [x] r rfl)
    (.seq .new (.seq a (.seq b (.seq .free .free)))))
  omega

def rev : Job := .seq .new (.seq (pull 0) dropNext)

theorem rev_ok (x : Bits) (r : Store) :
    Run rev (x :: r) (x.reverse :: r) (6*x.length+15) := by
  have h := pull_ok [] x [] r rfl
  simp only [List.nil_append, List.append_nil, List.length_nil] at h
  apply Run.weaken (Run.seq .new (.seq h (drop_ok _ _ _)))
  simp only [List.length_reverse, List.length_nil]
  omega

def literal : Bits → Job
  | [] => .new
  | b :: w => .seq (literal w) (.put 0 b)

theorem literal_ok (w : Bits) (r : Store) :
    Run (literal w) r (w :: r) (2*w.length+1) := by
  induction w with
  | nil => exact .new
  | cons b w ih =>
    apply Run.weaken (Run.seq ih (Run.put (l := []) rfl))
    rw [List.length_cons]
    omega

end UniformPair.Flow
