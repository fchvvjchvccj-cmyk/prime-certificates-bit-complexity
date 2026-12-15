import BitRace.Replay.PowerClosed

/-! The containment property is preserved by the earlier scalar
graphs, taking a common multiple of the local reduced degrees.
No assumption on the signs of the candidate powers is needed here. -/
namespace BitRace.PowerClass.Lower
open Finset Scalar
variable {n h k p t e i j m : ℕ} {a : ℕ → ℕ} {L : Fin m → Edge}

def Narrow (n e : ℕ) : Shape → Prop
  | .leaf h => index n h ∣ e
  | .join l r _ L => Narrow n e l ∧ Narrow n e r ∧
      ∀ i, index n (Nat.lcm (L i).u (L i).v) ∣ e

theorem scalar_join (left : Covers n h e) (right : Covers n k e) (fit : Joint n h k t a L)
    (combine : ∀ i, index n (Nat.lcm (L i).u (L i).v) ∣ e) :
    Covers n (Nat.lcm h k) e := by
  apply overlap left right
  intro x odd cop i j l r
  apply Nat.ModEq.of_dvd fit.1
  apply Nat.modEq_and_modEq_iff_modEq_lcm.mp
  constructor
  · have c := left.2.1.of_dvd_right (Nat.gcd_dvd_left h k)
    exact (periodic (Nat.gcd_pos_of_pos_left k (by have := left.1;omega)) c).mp
      ((l.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (r.of_dvd (Nat.gcd_dvd_right _ _)))
  · rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
    apply Finset.lcm_dvd
    intro i _
    obtain ⟨u,uh,v,vk,ok⟩ := fit.2 i
    have sub := Nat.lcm_dvd (uh.trans (Nat.dvd_lcm_left h k)) (vk.trans (Nat.dvd_lcm_right h k))
    have cover := basic ok.sound.1 ok.sound.2.1 (combine i)
    have hit := cover.2.2 x odd (cop.of_dvd_right sub)
    exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp
      (link u v uh vk left.2.1 right.2.1 l r hit))

theorem shape {T : Shape} (ok : Shape.Valid n t a T) (limit : Narrow n e T) :
    Covers n T.base e := by
  induction T with
  | leaf h =>
    have v := Entry.sound ok
    exact basic v.1 v.2.1 limit
  | join _ _ _ _ ih jh =>
    exact scalar_join (ih ok.1 limit.1) (jh ok.2.1 limit.2.1) ok.2.2 limit.2.2

end BitRace.PowerClass.Lower
