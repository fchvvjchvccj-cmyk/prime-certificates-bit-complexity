import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Iteration

namespace UniformPair.Flow

variable {I J : Type} {B : I → ℕ} {G : I → Store} {x y : I → Bits}
  {f g : I → ℕ}

def marks (n : ℕ) := List.replicate n false

theorem marklen (n : ℕ) : (marks n).length = n := List.length_replicate

abbrev Unary (B : I → ℕ) (G : I → Store) (f : I → ℕ) :=
  Can B G (fun i => marks (f i))

theorem Unary.bound (h : Unary B G f) : Bound B f :=
  h.small.mono (fun i => (marklen (f i)).symm.le)

abbrev Tick (I : Type) (f : I → ℕ) := (i : I) × Fin (f i)

def tick {I : Type} {f : I → ℕ} (F : I → ℕ → Bits) (p : Tick I f) : Edge :=
  ⟨F p.1 (p.2.val+1), false, marks p.2.val, F p.1 p.2.val⟩

theorem down {F : I → ℕ → Bits} (h : Unary B G f)
    (a : Can B G (fun i => F i (f i))) {M : I → ℕ} (hm : Bound B M)
    (size : ∀ i k, k ≤ f i → (F i k).length ≤ M i)
    (step : ∀ {J : Type} (e : J → I) (H : J → Store) (k : J → ℕ),
      Extends B G e H → (∀ j, k j < f (e j)) → Unary (fun j => B (e j)) H k →
      Can (fun j => B (e j)) H (fun j => F (e j) (k j+1)) →
      Can (fun j => B (e j)) H (fun j => F (e j) (k j))) :
    Can B G (fun i => F i 0) := by
  let e : Tick I f → I := fun p => p.1
  have path (i : I) (m : ℕ) (le : m ≤ f i) :
      Path e (tick F) i (F i m) (marks m) (F i 0) := by
    induction m with
    | zero => exact .nil
    | succ k ih =>
      rw [marks, List.replicate_succ]
      exact Path.cons (e := e) (s := tick F) ⟨i,k,le⟩ rfl (ih (by omega))
  refine iterate h a (fun i => path i _ le_rfl)
    (hm.mono (fun i => size i 0 (by omega)))
    ((hm.comp e).mono (fun p => size _ _ p.2.isLt))
    ((h.bound.comp e).mono (fun p => (marklen p.2.val).le.trans p.2.isLt.le)) ?_
  intro J j H he ho _ hr
  exact step _ H (fun p => (j p).2.val) he (fun p => (j p).2.isLt) hr ho

theorem count_ok (x : Bits) (r : Store) (k : ℕ) :
    Run (.loop 1 (fun _ => .put 0 false)) (marks k :: x :: r)
      (marks (x.length+k) :: [] :: r) (2*x.length+1) := by
  induction x generalizing k with
  | nil => simpa using (Run.done (i := 1) (f := fun _ => .put 0 false) (l := [marks k]) (r := r) rfl)
  | cons b x ih =>
    rw [List.length_cons, show x.length+1+k = x.length+(k+1) by omega]
    have ht := ih (k+1)
    rw [show marks (k+1) = false :: marks k by simp [marks, List.replicate_succ]] at ht
    apply Run.weaken (Run.more (f := fun _ => .put 0 false) (b := b) (l := [marks k]) rfl (Run.put (l := []) rfl) ht)
    omega

theorem Can.length (h : Can B G x) : Unary B G (fun i => (x i).length) := by
  refine ⟨h.small.mono (by intro i; rw [marklen]), fun d => ?_⟩
  obtain ⟨p,t,ht,hp⟩ := h.build d
  refine ⟨.seq p (.seq .new (.seq (.loop 1 (fun _ => .put 0 false)) dropNext)),
    _, ht.add (h.small.scale 6 16), fun i l r hl => ?_⟩
  apply Run.weaken (.seq (hp i l r hl) (.seq .new (.seq (count_ok _ _ 0)
    (drop_ok (marks (x i).length) [] _))))
  rw [marklen, List.length_nil]
  omega

theorem Can.drop (h : Can B G x) (u : Unary B G f) :
    Can B G (fun i => (x i).drop (f i)) := by
  let F := fun i k => (x i).drop (f i-k)
  have init : Can B G (fun i => F i (f i)) := h.eq (by simp [F])
  have base := down u init h.small (by simp [F]) (by
    intro J e H k ext lt _ old
    apply old.tail.eq
    intro j
    unfold F
    rw [List.tail_drop, show f (e j) - (k j+1) + 1 = f (e j) - k j by have := lt j; omega])
  exact base

theorem Unary.add (a : Unary B G f) (b : Unary B G g) : Unary B G (fun i => f i + g i) := by
  let F := fun i k => marks (f i + (g i - k))
  have init : Can B G (fun i => F i (g i)) := a.eq (by simp [F])
  refine down (F := F) b init (a.bound.add b.bound) ?_ ?_
  · intro i k _
    rw [marklen]
    omega
  · intro J e H k ext lt _ old
    apply (old.push false).eq
    intro j
    unfold F marks
    rw [show f (e j) + (g (e j) - k j) = f (e j) + (g (e j) - (k j+1))+1 by
      have := lt j; omega, List.replicate_succ]

theorem Unary.mul (a : Unary B G f) (b : Unary B G g) : Unary B G (fun i => f i * g i) := by
  let F := fun i k => marks (f i * (g i - k))
  have init : Can B G (fun i => F i (g i)) := (Can.const []).eq (by simp [F, marks])
  refine down (F := F) b init (a.bound.mul b.bound) ?_ ?_
  · intro i k _
    rw [marklen]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  · intro J e H k ext lt _ old
    apply (Unary.add (f := fun j => f (e j) * (g (e j) - (k j+1))) old (ext a)).eq
    intro j
    unfold F
    dsimp only
    rw [← Nat.mul_succ, show (g (e j) - (k j+1)).succ = g (e j) - k j by have := lt j; omega]

end UniformPair.Flow
