import BitRace.EF.Criterion.Wiring

/-! 给每列附加固定宽的不变数据。原两向变换作用在主负载上，
    附加数据每次往返都要实际读取和写入。 -/

namespace BitRace.EF.Criterion.Sweep

variable {Q D : Type} {m w : ℕ}

def orient (d : Bool) (c : Column m) : Column m := if d then revCol c else c

theorem twice (d : Bool) (c : Column m) : orient d (orient d c) = c := by
  cases d
  · rfl
  · apply Subtype.ext
    exact List.reverse_reverse _

def put (e : Column m × D ≃ Column w) (d : Bool) (c : Column m) (a : D) :=
  orient d (e (orient d c,a))

def attach (e : Column m × D ≃ Column w) (d : Bool) (cs : List (Column m)) (l : List D) :=
  List.zipWith (put e d) cs l

def extend (e : Column m × D ≃ Column w) (g : Bool → Rule Q m)
    (d : Bool) : Rule Q w := fun q c =>
  let p := e.symm (orient d c)
  let v := g d q (orient d p.1)
  (v.1,put e d v.2 p.2)

theorem walk_attach (e : Column m × D ≃ Column w) (g : Bool → Rule Q m) (d : Bool) (q : Q)
    {cs : List (Column m)} {l : List D} (h : cs.length = l.length) :
    walk (extend e g d) q (attach e d cs l) =
    ((walk (g d) q cs).1, attach e d (walk (g d) q cs).2 l) := by
  induction cs generalizing q l with
  | nil => rfl
  | cons c cs ih =>
    cases l with
    | nil => simp at h
    | cons a l =>
      have he : extend e g d q (put e d c a) =
          ((g d q c).1,put e d (g d q c).2 a) := by simp [put,extend,twice]
      have h₁ := ih (g d q c).1 (l := l) (by simpa using h)
      simp only [attach] at h₁ ⊢
      simp only [List.zipWith_cons_cons, walk, he, h₁]

theorem flip_attach (e : Column m × D ≃ Column w) (d : Bool)
    {cs : List (Column m)} {l : List D} (h : cs.length = l.length) :
    flip (attach e d cs l) = attach e (!d) (flip cs) l.reverse := by
  have hr {w : ℕ} (c : Column w) : revCol (revCol c) = c := by
    apply Subtype.ext
    exact List.reverse_reverse _
  have he : (fun x y => revCol (put e d x y)) = (fun x y => put e (!d) (revCol x) y) := by
    funext x y
    cases d <;> simp [put,orient,hr]
  simp only [flip,attach,List.map_zipWith, List.reverse_zipWith h, he,
    ← List.map_reverse, List.zipWith_map_left]

theorem both_attach (e : Column m × D ≃ Column w) (g : Bool → Rule Q m) (q : Q)
    {cs : List (Column m)} {l : List D} (h : cs.length = l.length) :
    both (extend e g) q (attach e false cs l) =
      ((both g q cs).1,attach e false (both g q cs).2 l) := by
  have h₁ := (length_walk (g false) q cs).trans h
  have h₂ := (flip_length _).trans (h₁.trans (List.length_reverse (as := l)).symm)
  have h₃ := (length_walk (g true) (walk (g false) q cs).1 (flip (walk (g false) q cs).2)).trans h₂
  simp only [both,walk_attach e g false q h,flip_attach e false h₁,Bool.not_false,
    walk_attach e g true _ h₂,flip_attach e true h₃,Bool.not_true,List.reverse_reverse]

end BitRace.EF.Criterion.Sweep
