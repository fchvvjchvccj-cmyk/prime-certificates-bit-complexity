import BitRace.Replay.ShiftCore

/-! Reuse each finite shape and its alignment tests with an
arbitrary verified local criterion, including hybrid tables. -/
namespace BitRace.PowerClass.Shift.Wiring
open Finset Scalar
variable {n h k m p : ℕ} {C : ℕ → Prop}

def Joint (n h k : ℕ) (C : ℕ → Prop) (L : Fin m → Edge) :=
  Nat.gcd (period n h) (period n k) ∣ share n h k L ∧
  ∀ i, let e := L i
       0 < e.u ∧ e.u ∣ h ∧ 0 < e.v ∧ e.v ∣ k ∧ C (Nat.lcm e.u e.v)

theorem align (safe : ∀ h, C h → Restricts n h) {x y : ℕ} {L : Fin m → Edge} (ph : 0 < h)
    (a : n.Coprime h) (b : n.Coprime k) (hx : p ≡ n^x [MOD h]) (hy : p ≡ n^y [MOD k])
    (hp : p.Prime) (dv : p ∣ n) (fit : Joint n h k C L) :
    x ≡ y [MOD Nat.gcd (period n h) (period n k)] := by
  apply Nat.ModEq.of_dvd fit.1
  apply Nat.modEq_and_modEq_iff_modEq_lcm.mp
  constructor
  · have c := a.of_dvd_right (Nat.gcd_dvd_left h k)
    exact (periodic (Nat.gcd_pos_of_pos_left k ph) c).mp
      ((hx.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (hy.of_dvd (Nat.gcd_dvd_right _ _)))
  · rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
    apply Finset.lcm_dvd
    intro i _
    obtain ⟨u,uh,v,vk,ok⟩ := fit.2 i
    exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp
      (link u v uh vk a b hx hy ((safe _ ok).2.2 p hp dv)))

theorem combine (safe : ∀ h, C h → Restricts n h) {L : Fin m → Edge} (left : Restricts n h)
    (right : Restricts n k) (fit : Joint n h k C L) : Restricts n (Nat.lcm h k) := by
  have ph := left.1
  have pk := right.1
  have positive := Nat.lcm_pos (by omega : 0 < h) (by omega : 0 < k)
  have large := Nat.le_of_dvd positive (Nat.dvd_lcm_left h k)
  have a := left.2.1
  have b := right.2.1
  refine ⟨by omega,(a.mul_right b).of_dvd_right
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)),?_⟩
  intro p hp dv
  obtain ⟨x,_,hx⟩ := left.2.2 p hp dv
  obtain ⟨y,_,hy⟩ := right.2.2 p hp dv
  exact assemble (by omega) (by omega) a b hx hy (align safe (by omega) a b hx hy hp dv fit)

def On (n : ℕ) (C : ℕ → Prop) : Shape → Prop
  | .leaf h => C h
  | .join l r _ L => On n C l ∧ On n C r ∧ Joint n l.base r.base C L

theorem force (safe : ∀ h, C h → Restricts n h) {T} (ok : On n C T) : Restricts n T.base := by
  induction T with
  | leaf _ => exact safe _ ok
  | join _ _ _ _ ih jh => exact combine safe (ih ok.1) (jh ok.2.1) ok.2.2

theorem plug {R : Plan n} (ok : R.Valid) (cap : limit (threshold n^2) R)
    (labels : ∀ h, 1 < h → n.Coprime h → h ≤ threshold n^2 → C h) :
    On n C (Shape.erase R) := by
  induction R with
  | leaf h w =>
    have d := Local.sound ok
    exact labels _ d.1 d.2.1 cap
  | join l r m L ih jh =>
    rw [Shape.erase,On,Shape.base_erase,Shape.base_erase]
    refine ⟨ih ok.1 cap.1,jh ok.2.1 cap.2.1,ok.2.2.1,?_⟩
    intro i
    obtain ⟨u,uh,v,vk,pass⟩ := ok.2.2.2 i
    have d := Local.sound pass
    exact ⟨u,uh,v,vk,labels _ d.1 d.2.1 (cap.2.2 i)⟩

theorem finish (two : 2 ≤ n) (all : Restricts n h) (stop : Sign.End n h) :
    n.Prime := by
  rcases stop with ⟨wide,clear⟩|⟨N,D,E,B,fm,job⟩
  · exact exclude two wide all clear
  have sg : Centred.Compatible n h := by
    refine ⟨N,fm.sign,D+h*E,?_⟩
    rw [fm.expand]
    ring
  apply Centred.prime two fm _ job
  exact fun _ pp dvd => Centred.usable sg (all.2.2 _ pp dvd)

end BitRace.PowerClass.Shift.Wiring
