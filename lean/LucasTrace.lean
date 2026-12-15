import LucasDriver

/-! 只编码给定输入族的列边界状态。每次转换仍使用原列规则，压缩不读取未到达的列。 -/
namespace BitRace.EF.Criterion.LucasTrace
open Sweep
variable {A Q : Type} {w : ℕ}

/-- 实际表可以对同一状态的多个原像任选一个。非法状态落到固定默认值。 -/
noncomputable def pack (decode : A → Q) (base : A) (q : Q) : A := by
  classical
  exact if h : ∃ a, decode a = q then h.choose else base

theorem unpack (decode : A → Q) (base : A) {q : Q} (hq : q ∈ Set.range decode) :
    decode (pack decode base q) = q := by
  unfold pack
  rw [dite_eq_left (show ∃ a, decode a = q from hq)]
  exact Classical.choose_spec hq

noncomputable def rule (decode : A → Q) (base : A) (g : Rule Q w) : Rule A w := fun a c =>
  let v := g (decode a) c
  (pack decode base v.1,v.2)

def Seen (decode : A → Q) (g : Rule Q w) (q : Q) (l : List (Column w)) :=
  ∀ j ≤ l.length, (walk g q (l.take j)).1 ∈ Set.range decode

theorem simulate (decode : A → Q) (base : A) (g : Rule Q w) (q : Q)
    (l : List (Column w)) (ok : Seen decode g q l) :
    walk (rule decode base g) (pack decode base q) l =
      (pack decode base (walk g q l).1,(walk g q l).2) := by
  induction l generalizing q with
  | nil => rfl
  | cons c l ih =>
    have hq : q ∈ Set.range decode := ok 0 (Nat.zero_le _)
    have hr : Seen decode g (g q c).1 l := by
      intro j hj
      have h := ok (j+1) (Nat.succ_le_succ hj)
      rw [List.take_succ_cons,walk] at h
      exact h
    simp only [walk,rule,unpack decode base hq,ih _ hr]

def point (g : Bool → Rule Q w) (q : Q) (l : List (Column w)) (back : Bool) (j : ℕ) :=
  let f := walk (g false) q l
  if back then (walk (g true) f.1 ((Sweep.flip f.2).take j)).1
  else (walk (g false) q (l.take j)).1

theorem round (decode : A → Q) (base : A) (g : Bool → Rule Q w) (q : Q)
    (l : List (Column w)) (ok : ∀ b j, j ≤ l.length → point g q l b j ∈ Set.range decode) :
    let y := both (fun b => rule decode base (g b)) (pack decode base q) l
    (decode y.1,y.2) = both g q l := by
  let f := walk (g false) q l
  have len : (Sweep.flip f.2).length = l.length := by
    rw [flip_length];exact length_walk _ _ _
  have a : Seen decode (g false) q l := ok false
  have b : Seen decode (g true) f.1 (Sweep.flip f.2) := by
    intro i hi
    exact ok true i (by omega)
  have last := b _ le_rfl
  rw [List.take_length] at last
  dsimp only [both]
  rw [simulate decode base _ _ _ a]
  dsimp only
  rw [simulate decode base _ _ _ b]
  exact Prod.ext (unpack decode base last) rfl

end BitRace.EF.Criterion.LucasTrace
