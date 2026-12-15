import LucasTiles

/-! 在每个宽窗口内按方向解码和编码。列内反序与列间反序分别验证。 -/
namespace BitRace.EF.Criterion.LucasTileSweep
open Sweep
variable {w v : ℕ} {Q : Type}
variable (f : Column w → Column v)

def orient (b : Bool) (c : Column w) : Column v :=
  if b then revCol (f (revCol c)) else f c

private theorem inj (hf : Function.Injective f) (b : Bool) : Function.Injective (orient f b) := by
  cases b
  · exact hf
  · have h {k : ℕ} : Function.Injective (revCol (m := k)) := Function.LeftInverse.injective Mont.rev_rev
    exact h.comp (hf.comp h)

noncomputable def rule (g : Bool → Rule Q w) (b : Bool) : Rule Q v := fun q c =>
  let _ : Nonempty (Column w) := ⟨⟨List.replicate w false,by simp⟩⟩
  let y := g b q (Function.invFun (orient f b) c)
  (y.1,orient f b y.2)

variable (hf : Function.Injective f) (g : Bool → Rule Q w)
include hf in
private theorem scan (b : Bool) (q : Q) (l : List (Column w)) :
    walk (rule f g b) q (l.map (orient f b)) =
      let y := walk (g b) q l
      (y.1,y.2.map (orient f b)) := by
  let _ : Nonempty (Column w) := ⟨⟨List.replicate w false,by simp⟩⟩
  have h := Function.leftInverse_invFun (inj f hf b)
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,walk,rule,h _,ih]

private theorem turn (b : Bool) (l : List (Column w)) :
    Sweep.flip (l.map (orient f b)) = (Sweep.flip l).map (orient f (!b)) := by
  cases b <;> simp [Sweep.flip,Function.comp_def,orient,Mont.rev_rev]

include hf in
theorem correct (q : Q) (l : List (Column w)) :
    both (rule f g) q (l.map f) =
      let y := both g q l
      (y.1,y.2.map f) := by
  change both (rule f g) q (l.map (orient f false)) = _
  simp only [both,scan f hf,turn,Bool.not_false,Bool.not_true]
  rfl

end BitRace.EF.Criterion.LucasTileSweep
