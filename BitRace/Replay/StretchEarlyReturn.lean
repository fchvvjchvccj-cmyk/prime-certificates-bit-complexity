import BitRace.Replay.StretchBudgetDoor

/-! No residual run is needed for these two infinite-pattern rejection
laws. The successor table may even loop: only the prefix is visited. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door
open Wheel Replay
variable {K n : ℕ} {S : Type}

theorem stop (P : Plan S) (u : Wire K) (β : Bool) (hk : 16384≤K)
    (hb : 8*K≤n.size) (odd : Odd n) (hit : reject K n=true) :
    Runs (lift u P).C (lift u P).start [] (tape u n β) []
      (timed (spent K n) (.halt false)) ∧ ¬n.Prime ∧ 25*spent K n<2*n.size^2 := by
  have : NeZero n := ⟨odd.pos.ne'⟩
  have er : Fast.fails K (count K n) n=true := (positive K).1.symm.trans hit
  obtain ⟨big,hx⟩ := parameters hk hb β
  refine ⟨?_,safe odd hit,price hk hb odd⟩
  have r := run (C:=P.C) (s:=P.start) (t:=0) (yes:=false) (x:=mark β) (J:=count K n)
    (w:=[]) (a:=[]) (b:=[]) u (by omega) odd big rfl hx
    (fun h => Bool.noConfusion (er.symm.trans h))
  rw [Quick.cost,Quick.answer,Quick.signal,ite_eq_left er,ite_eq_left er,add_zero] at r
  rw [(positive K).2]
  exact r

theorem single_sweep (P : Plan S) (u : Wire K) (β : Bool) (hk : 16384≤K)
    (hb : 8*K≤n.size) (odd : Odd n) (h : n%2^K≠1) (d : 19∣n) :
    Runs (lift u P).C (lift u P).start [] (tape u n β) []
      (timed (Mont.cycle K (count K n)) (.halt false)) := by
  have : NeZero n := ⟨odd.pos.ne'⟩
  have width : 0<count K n := lt_of_lt_of_le (by decide : 0<9) (packing hk hb rfl).1
  have bad : reject K n=true := by
    rw [(positive K).1,Fast.early odd (parameters hk hb β).1 width h,Fast.low_div,
        decide_eq_true d]
  have done := (stop P u β hk hb odd bad).1
  rw [(positive K).2,Fast.one_pass h] at done
  exact done

theorem partial_sweep (P : Plan S) (u : Wire K) (β : Bool) [NeZero n] (hk : 16384≤K)
    (s i : ℕ) (link : K*(s+1)=10*i+8) (hn : n=blind ((2^K)^(s+1))) :
    Tunnel.live K (count K n) n ∧
    Runs (lift u P).C (lift u P).start [] (tape u n β) []
      (timed (spent K n) (.halt false)) ∧ ¬n.Prime ∧ 25*spent K n<2*n.size^2 := by
  obtain ⟨hb,odd,escape,hit,_⟩ := new_family (J:=count K n) (by omega) s i link hn rfl
  have bad : reject K n=true := by
    rw [(positive K).1,Fast.fails,Blade.signal,hit,Bool.or_true]
  exact ⟨escape,stop P u β hk hb odd bad⟩

end BitRace.PowerClass.Stretch.Sparse.Descend.Door
