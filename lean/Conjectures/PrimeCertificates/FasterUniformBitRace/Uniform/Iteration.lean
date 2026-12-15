import Conjectures.PrimeCertificates.FasterUniformBitRace.Uniform.Feasible

namespace UniformPair.Flow

/-- 一次循环的证明标签仅用于说明计算。机器只读当前累积值、当前位和未读的后缀。 -/
structure Edge where
  old : Bits
  bit : Bool
  rest : Bits
  out : Bits

variable {I U : Type} {B : I → ℕ} {G : I → Store}
  {stream init result : I → Bits} {e : U → I} {s : U → Edge}

inductive Path (e : U → I) (s : U → Edge) (i : I) : Bits → Bits → Bits → Prop where
  | nil {w} : Path e s i w [] w
  | cons (u : U) (hu : e u = i) {y}
      (h : Path e s i (s u).out (s u).rest y) :
      Path e s i (s u).old ((s u).bit :: (s u).rest) y

def localEnv (s : Edge) (g : Store) := flag s.bit :: s.old :: s.rest :: g

def body (p : Job) (b : Bool) :=
  Job.seq (literal (flag b)) (.seq p (.seq dropNext dropNext))

theorem body_ok {p : Job} (a : Edge) {r : Store} {t : ℕ}
    (h : Run p (localEnv a r) (a.out :: localEnv a r) t) :
    Run (body p a.bit) (a.old :: a.rest :: r) (a.out :: a.rest :: r)
      (t + 8*a.out.length + 2*a.old.length + 40) := by
  apply Run.weaken (Run.seq (literal_ok _ _) (.seq h
    (.seq (drop_ok a.out (flag a.bit) _) (drop_ok a.out a.old _))))
  have : (flag a.bit).length ≤ 1 := by cases a.bit <;> decide
  omega

theorem path_run {p : Job} {i : I} (g : Store) (t : ℕ)
    (step : ∀ u, e u = i → Run (body p (s u).bit) ((s u).old :: (s u).rest :: g)
      ((s u).out :: (s u).rest :: g) t)
    {x w y : Bits} (path : Path e s i x w y) :
    Run (.loop 1 (body p)) (x :: w :: g) (y :: [] :: g) (w.length * (t+1) + 1) := by
  induction path with
  | @nil w => simpa using (Run.done (l := [w]) (i := 1) (r := g) (f := body p) rfl)
  | cons u hu h ih =>
    apply Run.weaken (Run.more (l := [(s u).old]) rfl (step u hu) ih)
    rw [List.length_cons, Nat.succ_mul]
    omega

def Local (B : I → ℕ) (G : I → Store) (e : U → I) (s : U → Edge) :=
  ∀ {J : Type} (f : J → U) (H : J → Store),
    Extends B G (fun j => e (f j)) H →
    Can (fun j => B (e (f j))) H (fun j => (s (f j)).old) →
    Can (fun j => B (e (f j))) H (fun j => flag (s (f j)).bit) →
    Can (fun j => B (e (f j))) H (fun j => (s (f j)).rest) →
    Can (fun j => B (e (f j))) H (fun j => (s (f j)).out)

abbrev Pad (U : Type) (d : ℕ) := U × {l : Store // l.length = d}

theorem prepare_body (d : ℕ)
    (old : Bound (fun u => B (e u)) (fun u => (s u).old.length))
    (rest : Bound (fun u => B (e u)) (fun u => (s u).rest.length))
    (step : Local B G e s) :
    ∃ (p : Job) (t : I → ℕ), Bound B t ∧ ∀ (u : U) (l r : Store), l.length = d →
      Run (body p (s u).bit) ((s u).old :: (s u).rest :: (l ++ (G (e u) ++ r)))
        ((s u).out :: (s u).rest :: (l ++ (G (e u) ++ r))) (t (e u)) := by
  let z := fun j : Pad U d => j.2.val ++ G (e j.1)
  let H := fun j : Pad U d => localEnv (s j.1) (z j)
  let size := fun j : Pad U d => B (e j.1)
  have ext : Extends B G (fun j : Pad U d => e j.1) H := by
    intro x hx
    exact (((((hx.comp (fun j : Pad U d => e j.1)).cover (fun j => j.2.val)
      d (fun j => j.2.property)).under _).under _).under _)
  have bo : Bound size (fun j => (s j.1).old.length) := old.comp Prod.fst
  have br : Bound size (fun j => (s j.1).rest.length) := rest.comp Prod.fst
  have bf : Bound size (fun j => (flag (s j.1).bit).length) := by
    apply (Bound.const 1).mono
    intro j
    cases (s j.1).bit <;> decide
  have calcStep : Can size H (fun j => (s j.1).out) :=
    step Prod.fst H ext ((Can.var bo).under _) (Can.var bf) (((Can.var br).under _).under _)
  obtain ⟨p,t,ht,hp⟩ := calcStep.build 0
  obtain ⟨a,ha⟩ := ((ht.add (calcStep.small.scale 8 0)).add (bo.scale 2 40))
  refine ⟨p,fun i => (B i+2)^a,⟨a, fun _ => le_rfl⟩,fun u l r hl => ?_⟩
  let j : Pad U d := ⟨u,l,hl⟩
  have main := hp j [] r rfl
  simp only [H, localEnv, z, List.nil_append, List.cons_append, List.append_assoc] at main
  apply (body_ok (s u) (r := l ++ (G (e u) ++ r)) main).weaken
  have hh := ha j
  dsimp only [j, size] at hh ⊢
  omega

theorem iterate (h : Can B G stream) (a : Can B G init)
    (path : ∀ i, Path e s i (init i) (stream i) (result i))
    (small : Bound B (fun i => (result i).length))
    (old : Bound (fun u => B (e u)) (fun u => (s u).old.length))
    (rest : Bound (fun u => B (e u)) (fun u => (s u).rest.length))
    (step : Local B G e s) : Can B G result := by
  refine ⟨small, fun d => ?_⟩
  obtain ⟨p,t,ht,hp⟩ := prepare_body d old rest step
  obtain ⟨q,u,hu,hq⟩ := h.build d
  obtain ⟨w,v,hv,hw⟩ := a.build (d+1)
  have hb := (h.small.mul (ht.add (Bound.const 1))).add (Bound.const 1)
  have hc := (hb.add (small.scale 4 11)).add (Bound.const 1)
  refine ⟨.seq q (.seq w (.seq (.loop 1 (body p)) dropNext)), _,
    (hu.add ((hv.add hc).add (Bound.const 1))).add (Bound.const 1), fun i l r hl => ?_⟩
  have loop := path_run (p := p) (l ++ (G i ++ r)) (t i)
    (fun j hj => by subst i; exact hp j _ _ hl) (path i)
  exact .seq (hq i l r hl) (.seq (hw i (stream i :: l) r (by simp [hl]))
    (.seq loop (drop_ok (result i) [] _)))

end UniformPair.Flow
