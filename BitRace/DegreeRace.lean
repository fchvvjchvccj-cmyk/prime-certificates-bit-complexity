import BitRace.Replay.DegreeCollection
import BitRace.Replay.DegreeMachine

/-! Degree cuts are optional leaves as well as alignment checks.
A verified shift network remains a fallback. -/
namespace BitRace.PowerClass.Degree
open Polynomial Sign Scalar Shift.Wiring
variable {n h t : ℕ}

inductive Ticket (n : ℕ) where
  | cut (P : Piece n)
  | pool (m : ℕ) (L : Fin m → Piece n)
  | legacy (c : Shift.Packet n)

def Entry (n t h : ℕ) : Ticket n → Prop
  | .cut F => h.Prime ∧ n.Coprime h ∧ F.Pass h
  | .pool m L => h.Prime ∧ n.Coprime h ∧ Collection n h m L
  | .legacy c => Shift.Entry n t h c

theorem Entry.sound {w : Ticket n} (ok : Entry n t h w) : Restricts n h := by
  cases w with
  | cut F =>
    have ph : h.Prime := ok.1
    let : Fact h.Prime := ⟨ph⟩
    exact Piece.sound ph.one_lt ok.2.1 (F:=F) ok.2.2
  | pool m L =>
    have ph : h.Prime := ok.1
    let : Fact h.Prime := ⟨ph⟩
    exact Collection.sound ph.one_lt ok.2.1 ok.2.2
  | legacy c => exact Shift.Entry.sound ok

def Found (n t : ℕ) :=
  2 ≤ n ∧ ∃ (T : Shape) (R : ℕ → Ticket n),
    On n (fun h => Entry n t h (R h)) T ∧ End n T.base

theorem sound (hit : Found n t) : n.Prime := by
  obtain ⟨two,T,R,v,e⟩ := hit
  exact finish two (Shift.Wiring.force (fun _ => Entry.sound) v) e

theorem all_small (hp : n.Prime) (big : 65 ≤ n.size) (t : ℕ) : Found n t := by
  obtain ⟨T,⟨two,v,wide,fine⟩,cap,_⟩ := PowerClass.supply hp big
  obtain ⟨R,labels⟩ := Shift.collect hp t
  have supply' (h : ℕ) : ∃ x : Ticket n, 1 < h → n.Coprime h →
      h ≤ threshold n^2 → Entry n t h x := by
    by_cases hit : h.Prime ∧ n.Coprime h ∧ 2 ≤ Lower.index n h
    · obtain ⟨P,ok,_⟩ := middle hp hit.2.1 hit.1.one_lt hit.2.2
      exact ⟨.cut P,fun _ _ _ => ⟨hit.1,hit.2.1,ok⟩⟩
    exact ⟨.legacy (R h),labels h⟩
  choose W work using supply'
  refine ⟨two,Shape.erase T,W,plug v cap work,Or.inl ?_⟩
  rw [Shape.base_erase]
  exact ⟨wide,fine⟩

theorem exactness (big : 65 ≤ n.size) : Found n t ↔ n.Prime :=
  ⟨sound,fun hp => all_small hp big t⟩

open Replay.Composite.Ternary Focus Scalar.Triangular EF.Criterion EF.Criterion.MulDigit
  EF.Criterion.Mont EF.Criterion.Sweep
variable {K M : ℕ} {S Q : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

theorem solve [Fintype Q] [Fintype S] (D : Scout e d M Q)
    (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (ans : ∀ n z, Focus.live (Brief.keep K) M (Sample.width 0) n z →
      (T.yes n z = true ↔ Found n (seed K n z)))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (Coin.cap p.size))
    (fallback : Coin.Fallback D T) : D3.Frozen := by
  apply Coin.solve D T hk hm _ limit fallback
  intro n z hit
  have big : 65 ≤ n.size := by have := hit.1;omega
  exact ((ans n z hit).trans (Degree.exactness big)).trans (Shift.exactness big).symm

end BitRace.PowerClass.Degree
