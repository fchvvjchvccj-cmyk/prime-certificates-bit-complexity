import BitRace.Replay.ScalarBulk

/-! Store one scalar per nontrivial leaf or cross check.
The shape contains only moduli and the selected pairs. -/
namespace BitRace.PowerClass.Scalar
open Finset
variable {n h k p m t : ℕ} {a : ℕ → ℕ}

def Entry (n h t : ℕ) (a : ℕ → ℕ) :=
  (1 < h ∧ n.Coprime h ∧ period n h = h.totient) ∨ Accept n h t (a h)

theorem Entry.sound (ok : Entry n h t a) : Restricts n h := by
  rcases ok with ⟨hi,cop,full⟩|pass
  · exact ⟨hi,cop,fun _ _ dv => universal hi cop full dv⟩
  exact constrain pass

def Data (n t : ℕ) (a : ℕ → ℕ) :=
  ∀ h : ℕ, 1 < h → n.Coprime h → h ≤ threshold n ^ 2 → Entry n h t a

theorem collect (ok : Ready n t) : ∃ a, Data n t a := by
  have pick (h : ℕ) : ∃ c, 1 < h → n.Coprime h → h ≤ threshold n ^ 2 → Accept n h t c := by
    by_cases branch : 1 < h ∧ n.Coprime h ∧ h ≤ threshold n ^ 2
    · obtain ⟨c,yes⟩ := ok h branch.1 branch.2.1 branch.2.2
      exact ⟨c,fun _ _ _ => yes⟩
    exact ⟨0,fun a b d => (branch ⟨a,b,d⟩).elim⟩
  choose a ha using pick
  exact ⟨a,fun h hi cp size => Or.inr (ha h hi cp size)⟩

structure Edge where
  u : ℕ
  v : ℕ

noncomputable def share (n h k : ℕ) (L : Fin m → Edge) :=
  Nat.lcm (period n (Nat.gcd h k)) (univ.lcm (fun i =>
    Nat.gcd (period n (L i).u) (period n (L i).v)))

def Joint (n h k t : ℕ) (a : ℕ → ℕ) (L : Fin m → Edge) :=
  Nat.gcd (period n h) (period n k) ∣ share n h k L ∧
  ∀ i, let e := L i
       0 < e.u ∧ e.u ∣ h ∧ 0 < e.v ∧ e.v ∣ k ∧ Entry n (Nat.lcm e.u e.v) t a

theorem align {c : ℕ → ℕ} {x y : ℕ} {L : Fin m → Edge} (ph : 0 < h)
    (a : n.Coprime h) (b : n.Coprime k) (hx : p ≡ n^x [MOD h]) (hy : p ≡ n^y [MOD k])
    (hp : p.Prime) (dv : p ∣ n) (fit : Joint n h k t c L) :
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
      (link u v uh vk a b hx hy (ok.sound.2.2 p hp dv)))

theorem combine {c : ℕ → ℕ} {L : Fin m → Edge} (left : Restricts n h)
    (right : Restricts n k) (fit : Joint n h k t c L) : Restricts n (Nat.lcm h k) := by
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
  exact assemble (by omega) (by omega) a b hx hy (align (by omega) a b hx hy hp dv fit)

inductive Shape where
  | leaf (h : ℕ)
  | join (l r : Shape) (m : ℕ) (L : Fin m → Edge)

namespace Shape

def base : Shape → ℕ
  | leaf h => h
  | join l r _ _ => Nat.lcm l.base r.base

def Valid (n t : ℕ) (a : ℕ → ℕ) : Shape → Prop
  | leaf h => Entry n h t a
  | join l r _ L => Valid n t a l ∧ Valid n t a r ∧ Joint n l.base r.base t a L

theorem force {T} (ok : Valid n t a T) : Restricts n T.base := by
  induction T with
  | leaf _ => exact Entry.sound ok
  | join _ _ _ _ ih jh => exact Scalar.combine (ih ok.1) (jh ok.2.1) ok.2.2

def erase : Plan n → Shape
  | .leaf h _ => leaf h
  | .join l r m L => join (erase l) (erase r) m (fun i => ⟨(L i).u,(L i).v⟩)

theorem base_erase (R : Plan n) : (erase R).base = R.base := by
  induction R with
  | leaf => rfl
  | join _ _ _ _ ih jh => rw [erase,base,Plan.base,ih,jh]

theorem change {R : Plan n} (ok : R.Valid) (cap : limit (threshold n^2) R)
    (labels : Data n t a) : Valid n t a (erase R) := by
  induction R with
  | leaf h w =>
    have d := Local.sound ok
    exact labels _ d.1 d.2.1 cap
  | join l r m L ih jh =>
    rw [erase,Valid,base_erase,base_erase]
    refine ⟨ih ok.1 cap.1,jh ok.2.1 cap.2.1,ok.2.2.1,?_⟩
    intro i
    obtain ⟨u,uh,v,vk,pass⟩ := ok.2.2.2 i
    have d := Local.sound pass
    exact ⟨u,uh,v,vk,labels _ d.1 d.2.1 (cap.2.2 i)⟩

end Shape

def Found (n t : ℕ) :=
  ∃ T : Shape, ∃ a : ℕ → ℕ, 2 ≤ n ∧ Shape.Valid n t a T ∧ n < T.base^2 ∧ Clean n T.base

theorem sound (ok : Found n t) : n.Prime := by
  obtain ⟨T,a,two,valid,wide,fine⟩ := ok
  exact exclude two wide (Shape.force valid) fine

theorem found (hp : p.Prime) (big : 65 ≤ p.size) (ok : Ready p t) : Found p t := by
  obtain ⟨T,⟨two,valid,wide,fine⟩,cap,_⟩ := supply hp big
  obtain ⟨a,h⟩ := collect ok
  refine ⟨Shape.erase T,a,two,Shape.change valid cap h,?_,?_⟩
  · rwa [Shape.base_erase]
  · rwa [Shape.base_erase]

end BitRace.PowerClass.Scalar
