import tools.e3.ExtraGate

/-! 双路合成。追加检查没有额外栈指令，目标跳转在整数带结束时决定。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep

variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch
variable {g' : ℕ}

def combinedHit (m n : ℕ) := hit n ∨ (enabled (meter m n) = true ∧ ∃ g, n = raw [g,g])

theorem extra_sound (hm : 0 < m) (cop : (m+1).Coprime 6)
    (big : 1 < n) (h : combinedHit m n) : ¬ n.Prime := by
  rcases h with e|⟨u,g,rfl⟩
  · exact sound_hit big e
  · exact sound_equal hm cop u

theorem catches (k : ℕ) (hk : 1 ≤ k) : combinedHit 18 (triple k) := by
  have high : 3 ≤ 3^k := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hk
  have size : Rad ≤ gap k-1 := by rw [gap,pow_add];unfold Rad;omega
  have yes := visits k size
  have dv : 18+1 ∣ (triple k).size-1 := by
    rw [triple_size,Nat.add_sub_cancel,gap]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  refine .inr ⟨?_,_,raw_triple k⟩
  rw [raw_triple,condition,← raw_triple]
  exact ⟨yes,rfl,dv⟩

abbrev Dual (m : ℕ) (S : Type) :=
  (ReadPlus m ⊕ Unit) ⊕ (Sieve (Unit ⊕ S) ⊕ Sieve (Unit ⊕ S))

def chooseTable (go : Bool → S) (c : Meter m) : Sieve S ⊕ Sieve S :=
  if enabled c then .inl (.inl .init) else .inr (jump go (ShapeTest.select c.1))

def augmented (m : ℕ) (J : Tail S) : Dual m S → Cmd (Dual m S) :=
  let go := Early.choose J.q
  let L := SingleLate.Wheel.back J.P
  storePlus (m:=m) (chooseTable go) (splitTable (forcedSieve go L) (attach go L))

theorem tail_runs (J : Tail S) (hn : Odd n) (big : 1 < n) (y : Bool) :
    Runs (SingleLate.Wheel.back J.P) (Early.choose J.q y) [] n.bits.reverse [] (outcome J n y) := by
  cases y with
  | true => exact .halt rfl
  | false => exact SingleLate.Wheel.keep (J.run n hn big)

theorem augmented_runs (m : ℕ) (J : Tail S) (hn : Odd n) (big : 1 < n) :
    ∃ y j, (y = true ↔ combinedHit m n) ∧ j ≤ rounds n.size ∧
      Runs (augmented m J) (.inl (.inl .one)) n.bits.tail [] []
        (timed (ticks n.size j) (outcome J n y)) := by
  by_cases on : enabled (meter m n) = true
  · obtain ⟨gs,rfl⟩ := parse hn
    have len := ((condition m _).mp on).2.1
    obtain ⟨a,b,rfl⟩ : ∃ a b, gs=[a,b] := by
      match gs with
      | [a,b] => exact ⟨a,b,rfl⟩
      | [] | [_] | _::_::_::_ => simp at len
    obtain ⟨y,j,eq,pos,le,run⟩ := checked a b
    refine ⟨y,j,?_,le,?_⟩
    · rw [eq]
      constructor
      · rintro rfl;exact .inr ⟨on,a,rfl⟩
      · rintro (h|⟨_,g,e⟩)
        · rw [exact_iff,goal,closed,expand] at h
          rcases h with ⟨_,all,_⟩|⟨all,_⟩ <;> exact (all b (by simp)).symm
        · have := unique_raw e
          simp at this
          exact this.1.trans this.2.symm
    · rw [ticks,ite_eq_right pos.ne',label,timed_add]
      apply carryPlus_odd _ hn big
      rw [chooseTable,ite_eq_left on]
      apply left_runs
      exact run _ _ _ _ (tail_runs J hn big y)
  · obtain ⟨y,j,eq,le,r⟩ := schedule hn big
    refine ⟨y,j,by simpa [combinedHit,on] using eq,le,?_⟩
    have next := tail_runs J hn big y
    rcases r with ⟨rfl,b⟩|⟨lo,b,run⟩
    · apply carryPlus_odd _ hn big
      rw [chooseTable,ite_eq_right on,(meter_eq _ _).1,← quick,b]
      exact right_runs _ _ _ (skip _ _ next)
    · rw [ticks,ite_eq_right (by omega : j ≠ 0),label,timed_add]
      apply carryPlus_odd _ hn big
      rw [chooseTable,ite_eq_right on,(meter_eq _ _).1,← quick,b]
      exact right_runs _ _ _ (run _ _ _ _ _ next)

end BitRace.Replay.Composite.ShapeTest
