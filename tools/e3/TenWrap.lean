import tools.e3.TenPeek

/-! 在任意足长三轨帧上安装十列门。原判号随控制状态传递，包括所有更长的合法帧。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame.Peek
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power (reroute mapped)
open LucasSweep (Codec ready)
open BitRace.Marked.MontGuard Focus
open LucasCache (span)
variable {K N n x : ℕ} {S : Type} {tree : Tree}

def skip (K N n x : ℕ) := decide (10 < N) || keep K 10 n x

theorem wrap (d : Codec K) (q : S) (L : S → Cmd S) (big : 10 ≤ N)
    (hx : x < (2^K)^N) (hn : n < (2^K)^N)
    (r : Runs L q [] (stack (ready d N x n) []) [] tree) :
    Runs (code (N:=10) d q L) (entry d) [] (stack (ready d N x n) []) []
      (if skip K N n x then timed (span K 10+1+1+span K 10) tree
       else timed (span K 10+1) (.halt false)) := by
  rcases big.eq_or_lt with eq|gt
  · subst N
    rw [stack,← LucasTrie.frameSeed d hx hn] at r ⊢
    have a := read d q L (LucasTrie.seed K 10 x n) false r
    have sx : (LucasTrie.seed K 10 x n).1.val=x := Nat.mod_eq_of_lt hx
    have sn : (LucasTrie.seed K 10 x n).2.val=n := Nat.mod_eq_of_lt hn
    rw [sx,sn] at a
    exact a
  · obtain ⟨s,a,h⟩ := prefix_exists d 10 (N-11) x n
    rw [show 10+(N-11)+1=N by omega] at h
    rw [h] at r ⊢
    have z := read d q L s true r
    simp only [skip,gt,decide_true,Bool.true_or,ite_true] at z ⊢
    exact z

abbrev Panel (S : Type) := LucasWatch.Verdict × Addr 16384 10 S
variable {d : Codec 16384}
    (J : LucasFocus.Job d (Brief.keep 16384) 131072 (Sample.width 0) S)

noncomputable def program : Panel S → Cmd (Panel S) := fun p =>
  mapped (Prod.mk p.1) (code d (J.enter p.1) J.code p.2)

theorem wired (f : LucasWatch.Verdict) (p : Addr 16384 10 S) :
    program J (f,p) = mapped (Prod.mk f) (code d (J.enter f) J.code p) := rfl

def allow (n : ℕ) (z : Bits) := skip 16384 (limbs n.size 16384) n (Marked.base z)

theorem stop_time (j : ℕ) : timed j (.halt false) = TwoTests.ticks j false :=
  Frame.timed_ticks j 0 false

noncomputable def guard : LucasFocus.Job d (Brief.keep 16384) 147456 (Sample.width 0) (Panel S) where
  code := program J
  enter f := (f,entry d)
  yes n z := if allow n z then J.yes n z else false
  steps n z := if allow n z then 983082 + J.steps n z else 491541
  run n z h clear := by
    have big := h.1
    have old : Focus.live (Brief.keep 16384) 131072 (Sample.width 0) n z := ⟨by omega,h.2⟩
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (h.2.2.1.trans (Brief.one n.size))
    have raw := J.run n [c] old clear
    let N := limbs n.size 16384
    have lo : 10 ≤ N := by unfold N limbs;omega
    have pn := Nat.lt_size.mp (show 1 < n.size by omega)
    have hx := marker_bound (by omega : 131072 ≤ n.size) c
    have fit : 4*n ≤ (2^16384)^N := (LucasWatch.fit (by decide : 0 < 16384) h.2.1.pos).2.1
    let f := LucasStop.measure d (ready d N (Marked.base [c]) n)
    have a := wrap d (J.enter f) J.code lo (by omega : Marked.base [c] < (2^16384)^N)
      (by omega : n < (2^16384)^N) raw
    have passed := reroute (L:=code (N:=10) d (J.enter f) J.code) (program J) (Prod.mk f) (wired J f) a
    change Runs _ _ _ _ _ (TwoTests.ticks (if allow n [c] then 983082 + J.steps n [c] else 491541)
      (if allow n [c] then J.yes n [c] else false))
    change Runs _ _ _ _ _ (if allow n [c] then timed 983082 (TwoTests.ticks (J.steps n [c]) (J.yes n [c]))
      else timed 491541 (.halt false)) at passed
    cases eq : allow n [c] <;> simp only [eq,Bool.false_eq_true,ite_true,ite_false] at passed ⊢
    · rw [stop_time] at passed
      exact passed
    · rw [← Frame.timed_ticks]
      exact passed

end BitRace.Replay.Composite.JetGate.TenFrame.Peek
