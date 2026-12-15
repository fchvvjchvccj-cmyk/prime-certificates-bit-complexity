import tools.e3.Octave
import BitRace.Replay.Composite.SquareBudget

/-! 可选的第五项。使用已有平方机自己的装载与尾部，不与计数筛的前缀重复计费。 -/
namespace BitRace.Replay.Composite.Octave

open SquareTest

def extended := suite ++ [SquareTest.family 14]

variable {m s x n K k : ℕ} {V : Type}

theorem fits (hk : 11 ≤ K) : FitsList K extended := by
  intro P hP
  rcases List.mem_append.mp hP with hp|hp
  · exact suite_fits hk P hp
  · obtain rfl := List.mem_singleton.mp hp
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 2*K)

theorem fifth (h : Sample s x n m) :
    caught extended n = true ∧ tried n extended = 5 := by
  obtain ⟨ho,hn⟩ := squared h
  simp [caught,suite] at ho
  simp [extended,suite,caught,tried,hn,ho]

variable [NeZero m] [NeZero K] [Fintype V]
    (B : Tail K extended (Spaced.guard m) V)
    (e : Addr (PC B ⊕ OddPlan.Extra) ≃ Fin (k+1))

theorem stopped (h : Sample s x n m) (hk : needed extended ≤ K)
    (hb : 4*K ≤ n.size) (c : Bits) :
    ((plan B).plan.machine e).ans n c = (false,[]) ∧
    ((plan B).plan.machine e).v n c =
      setup K n + 5*cost (rounds K n.size) (H K n.size) + 3 ∧
    ((plan B).plan.machine e).v n c < CM.V n.size := by
  obtain ⟨ho,hw,_⟩ := missed h
  obtain ⟨ha,ht⟩ := fifth h
  have hs : stop (Spaced.guard m) extended n := by simp [stop,ha]
  obtain ⟨bad,fast⟩ := reject B e ho hk hb hs c
  refine ⟨bad,?_,fast⟩
  rw [clock B e ho,ite_eq_left hs,front,hw,ha,spent,ht]
  simp

open BitRace.ShortOrder BitRace.WordScan

omit [NeZero m] in
/-- 原短字自身就满足预算。认证接口只负责确认这条叶上的输出。 -/
theorem exposed {S : Type} (D : Backend S) (h : Sample s x n m)
    {C : ℕ} (hc : C ≤ n.size) {z : Bits} (hz : z.length = WordScan.width n.size)
    (hw : Thirty.Writes D n z) :
    z.length ≤ budget n.size ∧ CM.V n.size + C < (D.tree n).time z+1 ∧
    (∀ auth, (∀ q, auth q = true → Nat.Prime q) → Prefix.Implements D auth n →
      (D.tree n).accept z = false) := by
  obtain ⟨q,v,i,hq,hd,hv,hi,pay⟩ := hw
  have ht := Thirty.cost (sizes h).2.2.2.1 hc (index h hq hd hv hi).2 pay
  have time := (D.clocks n z hz).1
  have hn := SquareTest.sound (squared h).2
  refine ⟨hz.trans_le (by have := width_budget n.size; omega),by omega,fun auth safe spec => ?_⟩
  exact (D.spec n _ hz).2.trans ((Request.on_composites D hn safe).mp spec _ hz)

/-- 仅向同一台计数机的尾部收取已能证明的费用，前缀时间由 direct 给出。 -/
theorem late (D : CountGap.Tail K (Spaced.guard m) V)
    (a : Addr (CountGap.PC K _ V ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (h : Sample s x n m) {C q i : ℕ} (hc : C ≤ n.size) (z : Bits)
    (hq : q.Prime) (hd : q ∣ n-1) {v : List ℕ} (hv : Chain v)
    (hi : v[i]? = some ((n-1)/q))
    (paid : n.size*(i-n.size/30) ≤ (D.tree n).time z) :
    CM.V n.size+C < ((CountGap.machine D).plan.machine a).v n z := by
  rw [direct D a h]
  have := Thirty.cost (sizes h).2.2.2.1 hc (index h hq hd hv hi).2 paid
  omega

end BitRace.Replay.Composite.Octave
