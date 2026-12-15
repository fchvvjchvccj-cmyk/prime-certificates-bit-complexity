import tools.e3.ShapePreview

/-! 若只有两项且必须继续进位，间距为二幂要求低字节全 1。可直接用读带摘要排除。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

def forced (q : Cursor) : Bool :=
  (q.2.2 == tag 1) && decide ((q.1.ref.getD 0).val ≠ 255)

def select (q : Cursor) : Option Bool :=
  match early q with
  | some y => some y
  | none => if forced q then some true else none

def summary (n : ℕ) := n.bits.tail.foldl watch start
def quick (n : ℕ) := select (summary n)

theorem summary_raw (gs : List ℕ) :
    summary (raw gs) = (collect fresh gs,tag 0,tag gs.length) := by
  rw [summary,fold_eq]
  change (walk action start (feed (raw gs))).1 = _
  rw [← (rows_eq gs).1]
  unfold start
  rw [traverse,zero_add,(rows_eq gs).2.2.1,(rows_eq gs).2.2.2]

theorem forced_hit (hn : Odd n) (slow : preview n = none)
    (f : forced (summary n) = true) : hit n := by
  obtain ⟨gs,rfl⟩ := parse hn
  rw [summary_raw,forced,Bool.and_eq_true] at f
  have len : gs.length=1 := single.mp (eq_of_beq f.1)
  obtain ⟨g,rfl⟩ := List.length_eq_one_iff.mp len
  have lo := (slow_iff _ _).mp slow |>.2
  simp at lo
  have ne : g%Rad ≠ 255 := by
    have eq := f.2
    rw [(header g []).1] at eq
    exact of_decide_eq_true eq
  rw [show raw [g] = 2^(g+1)+1 by simp [raw],pair_iff (by omega)]
  exact fun e => ne ((ShapeTest.split lo).mp e).1

theorem quick_pair (lo : Rad ≤ g) (ne : g%Rad ≠ 255) : quick (2^(g+1)+1) = some true := by
  have slow : preview (raw [g]) = none := (slow_iff g []).mpr (by simp [lo])
  change early (summary (raw [g])) = none at slow
  rw [show 2^(g+1)+1 = raw [g] by simp [raw],quick,select,slow]
  have eq : forced (summary (raw [g])) = true := by
    rw [summary_raw,forced,(header g []).1,Bool.and_eq_true]
    exact ⟨by rfl,decide_eq_true ne⟩
  simp [eq]

def Schedule (n : ℕ) (y : Bool) (j : ℕ) : Prop :=
  (j=0 ∧ quick n = some y) ∨
  (2 ≤ j ∧ quick n = none ∧
    ∀ {S : Type} (go : Bool → S) (L : S → Cmd S) (u v : Bits) (tree : Tree),
      Runs L (go y) u n.bits.reverse v tree →
      Runs (attach go L) (.inl .init) u n.bits.reverse v (timed (Stride.bill n.size j) tree))

theorem schedule (hn : Odd n) (big : 1 < n) :
    ∃ y j, (y = true ↔ hit n) ∧ j ≤ rounds n.size ∧ Schedule n y j := by
  obtain ⟨y,j,eq,le,r⟩ := profile hn big
  rcases r with ⟨rfl,a⟩|⟨lo,a,run⟩
  · change early (summary n) = some y at a
    exact ⟨y,0,eq,le,.inl ⟨rfl,by rw [quick,select,a]⟩⟩
  · change early (summary n) = none at a
    by_cases f : forced (summary n) = true
    · exact ⟨true,0,iff_of_true rfl (forced_hit hn a f),Nat.zero_le _,
        .inl ⟨rfl,by simp [quick,select,a,f]⟩⟩
    · exact ⟨y,j,eq,le,.inr ⟨lo,by simp [quick,select,a,f],run⟩⟩

end BitRace.Replay.Composite.ShapeTest
