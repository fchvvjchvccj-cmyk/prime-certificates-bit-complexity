import tools.e3.ShortWitness

/-! 同一模数同时覆盖原入口与不同字宽的算术标记式。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
variable {M n p m w i r s x c : ℕ} {z : Bits}

def Hard (n w r s i : ℕ) : Prop :=
  let X := raw w r i
  let a := X*s%n
  let T := root n 3
  let v := rest n 3
  let y := (a:ZMod n)^(v*T)
  X%64/8=r ∧ X.Coprime n ∧ 0 < a ∧ a < n ∧ a.Coprime n ∧
    (a:ZMod n)^12 ≠ 1 ∧ v < T ∧ y ≠ 1 ∧ y^T ≠ 1 ∧
    (∀ j ≤ Half.count n 3/2, y^(3^j) ≠ 1 ∧ y^(3^j) ≠ -1) ∧
    SquarePart.probe n a T v = false

theorem short_route (h : Trap n p m) (hw : 2 ≤ w) (hr : r < 8) (hs : s.Coprime n) :
    ∃ i < 2^w, Hard n w r s i := by
  obtain ⟨i,lt,tag,cp,unit,early,_,miss⟩ := word h hw hr hs
  let X := raw w r i
  let a := X*s%n
  have eq : (a:ZMod n) = (↑(X*s):ZMod n) := ZMod.natCast_mod _ _
  have live : a.Coprime n := (Nat.mod_modEq (X*s) n).gcd_eq.trans unit
  have pos : 0 < a := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.coprime_zero_left] at live
    exact h.large.ne' live
  have no : (a:ZMod n)^12 ≠ 1 := by
    rw [Ne,eq,← Nat.cast_pow,← Nat.cast_one (R:=ZMod n),ZMod.natCast_eq_natCast_iff]
    exact early
  have bad : SingleLate.Miss n a := by
    intro e dvd
    rw [eq]
    exact miss e dvd
  exact ⟨i,lt,tag,cp,pos,Nat.mod_lt _ h.odd.pos,live,no,h.fit,stages h.large bad⟩

theorem joint {A : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
    {f : Octant.Target 16384} {hk : 6 ≤ 16384}
    (B : Selected e hk f M 3 A) (tests : B.Tests)
    (hm : 131072 ≤ M) (hx : 0 < x) (b : ℕ) :
    ∃ n p m z, b ≤ n.size ∧ Stress M x n p m ∧
      (∀ d, 1 < d → d ≤ 2^(n.size/53) → ¬ d ∣ n) ∧
      Late M n (target f n) z ∧ Octant.pick f n z = true ∧
      Frame.Eighth.keep (f (MulDigit.digit 16384 n)) z = true ∧
      (∀ w r s : ℕ, 2 ≤ w → r < 8 → s.Coprime n → ∃ i < 2^w, Hard n w r s i) ∧
      let J := (B.trial le_rfl hm Nat.prime_three (by decide)).job le_rfl hm
      Runs J.L J.q []
        (stack (Frame.ready e (Octant.codec e hk f) (limbs n.size 16384) n (Marked.base z)) []) []
        (TwoTests.ticks (8+(Half.price 16384 n 3+B.steps n z)) false) := by
  obtain ⟨n,p,m,sz,h,no⟩ := family hm hx b
  obtain ⟨z,late,chosen,_,_⟩ := h.chosen f
  exact ⟨n,p,m,z,sz,h,no,late,chosen,(same_word B h.trap late tests).1,
    fun _ _ _ => short_route h.trap,selected_run B hm h.trap late tests⟩

end BitRace.Replay.Composite.DuoStop.Growing.Interval
