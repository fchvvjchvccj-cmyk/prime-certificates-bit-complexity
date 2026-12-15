import tools.e3.BeyondPass

/-! 对任何固定的补筛模数，给出进入深扫并原样转交后继的同一合数。 -/
namespace BitRace.Replay.Composite.ShapeTest.Beyond

open Stride Early
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop.Growing
variable {n p m b r s x h k : ℕ}


variable {S : Type}
open BitRace.Frame.Watch

theorem visits (k : ℕ) (hi : Rad ≤ width k-1) : quick (number k) = none := by
  rw [raw_eq]
  let gs := [width k-1,width k-1]
  have slow : early (summary (raw gs)) = none := (slow_iff _ _).mpr (by simp [hi])
  change select (summary (raw gs)) = none
  rw [select,slow]
  have f : forced (summary (raw gs)) ≠ true := by
    rw [summary_raw,forced,Ne,Bool.and_eq_true]
    exact fun u => (by decide : 2 ≠ 1) (single.mp (eq_of_beq u.1))
  simp [f]


theorem run_tail (J : Tail S) (hk : 256 ≤ width k-1) (hs : 8 ≤ 3^k)
    (hm : 0 < m) (le : m+1 ≤ 3^(k+1)) (cop : (m+1).Coprime 6) :
    let n := number k
    ∃ j, 2 ≤ j ∧ j ≤ rounds n.size ∧
      Runs (augmented m J) (.inl (.inl .one)) n.bits.tail [] []
        (timed (label n.size j) (J.tree n)) := by
  have hn : Odd (number k) := odd_rep (by omega : 0 < width k)
  have big : 1 < number k := Nat.lt_size.mp (by rw [bits];omega : 1 < (number k).size)
  have off : enabled (meter m (number k)) ≠ true :=
    fun u => misses hs hm le cop (.inr ⟨u,_,raw_eq k⟩)
  obtain ⟨y,j,e,hi,path⟩ := schedule hn big
  have no : y = false := Bool.eq_false_iff.mpr (fun t => misses hs hm le cop (.inl (e.mp t)))
  subst y
  rcases path with ⟨_,q⟩ | ⟨lo,q,run⟩
  · rw [visits k hk] at q
    contradiction
  · refine ⟨j,lo,hi,?_⟩
    rw [label,timed_add]
    apply carryPlus_odd _ hn big
    rw [chooseTable,ite_eq_right off,(meter_eq _ _).1,← quick,q]
    apply right_runs
    exact run _ _ _ _ _ (tail_runs J hn big false)

theorem family (J : Tail S) (B : ℕ) :
    ∃ n : ℕ, B < n.size ∧ 131072 ≤ n.size ∧ Odd n ∧ ¬ n.Prime ∧
      (∀ x, 0 < x → x ≤ max B n.size.size → x.Coprime n) ∧
      (∃ u j : ℕ, Odd u ∧ n-1=u*2^j ∧ 2^u ≡ 1 [MOD n]) ∧
      (∀ w r s : ℕ, 2 ≤ w → r < 8 → s.Coprime n →
        ∃ i < 2^w,
          let X := Interval.raw w r i
          X%64/8=r ∧ X.Coprime n ∧ (X*s).Coprime n ∧ ¬(X*s)^12 ≡ 1 [MOD n]) ∧
      ∀ m, 0 < m → m+1 ≤ max B n.size.size → (m+1).Coprime 6 →
        ¬ combinedHit m n ∧ ∃ j, 2 ≤ j ∧ j ≤ rounds n.size ∧
          Runs (augmented m J) (.inl (.inl .one)) n.bits.tail [] []
            (timed (label n.size j) (J.tree n)) := by
  let k := B+131072
  have g := growth k
  have high : 8 ≤ 3^k := by unfold k at *;omega
  have len := bits k
  have sz : B < (number k).size ∧ 131072 ≤ (number k).size ∧ 256 ≤ width k-1 ∧ 1024 ≤ 3^(k+1) := by
    rw [pow_succ]
    unfold k at *
    omega
  have bound : max B (number k).size.size ≤ 3^(k+1) := by
    apply max_le _ (digits k high)
    rw [pow_succ]
    unfold k at *
    omega
  refine ⟨number k,sz.1,sz.2.1,odd_rep (by omega : 0 < width k),composite k (by unfold k;omega),
    fun x pos small => clean k pos (small.trans bound),pretend k,?_,?_⟩
  · intro w r s hw hr hs
    have huge : 1024^12 < number k :=
      lt_of_lt_of_le (by decide : 1024^12 < 2^121) (Nat.lt_size.mp (by omega : 121 < (number k).size))
    exact scaled_words hw hr hs huge (fun d hd lim => clean k hd (lim.trans sz.2.2.2))
  · intro m hm le cop
    exact ⟨misses high hm (le.trans bound) cop,run_tail J sz.2.2.1 high hm (le.trans bound) cop⟩

end BitRace.Replay.Composite.ShapeTest.Beyond
