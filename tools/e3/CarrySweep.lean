import tools.e3.CarryEscape
import LucasSweep

/-! 三轨平方的真实接线。投影末段可批处理，升阶段逐轮保留检测出口。 -/
namespace BitRace.Replay.Composite.CarryTrap.Clock

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.EF.Criterion.LucasSweep
open BitRace.Marked.MontGuard

variable {S : Type} {P : S → Cmd S} {u a b : Bits} {s out : S} {n N K x v j c : ℕ}
    {codec : Codec K} {ι : Place K → S} {tree : Tree}

/-- 同表、同入口、同栈与同带只有一种完整运行树。 -/
theorem unique {t : Tree} (h : Runs P s u a b t) (g : Runs P s u a b tree) : t = tree := by
  induction h generalizing tree with
  | halt eq => cases g <;> grind
  | read eq _ ih | getA eq _ ih | getB eq _ ih | putA eq _ ih | putB eq _ ih =>
    cases g <;> grind
  | toss eq _ _ ih ij => cases g <;> grind

/-- 每次回扫之后都将新的模平方余数交还给比较分支。 -/
theorem one (code : Wired P codec ι out) (hn : 0 < N)
    (ho : Odd n) (hr : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (rep : x ≡ (2^K)^N*v [MOD n])
    (check : ∀ y, y < 2*n → y ≡ (2^K)^N*v^2 [MOD n] →
      Runs P out u (stack (ready codec N y n) a) b tree) :
    Runs P (ι (start K)) u (stack (ready codec N x n) a) b
      (timed (LucasSweep.bill K N) tree) := by
  apply square code hn ho hr hx
  intro y hy eq
  apply check y hy
  have hp := ((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N
  apply Nat.ModEq.cancel_left_of_coprime hp.symm
  exact (eq.trans (rep.mul rep)).trans (by ring_nf;exact Nat.ModEq.refl _)

/-- 若每次比较之后确实继续，迭代单次接线。比较可有单独费用、状态和栈尾。 -/
theorem observed {A B : ℕ → Bits} {fees : ℕ → ℕ} (code : Wired P codec ι out)
    (hn : 0 < N) (ho : Odd n) (hr : 4*n ≤ (2^K)^N)
    (hx : x < 2*n) (rep : x ≡ (2^K)^N*v [MOD n])
    (step : ∀ i < j, ∀ y, y < 2*n → y ≡ (2^K)^N*v^(2^(i+1)) [MOD n] →
      ∀ t, Runs P (ι (start K)) u (stack (ready codec N y n) (A (i+1))) (B (i+1)) t →
        Runs P out u (stack (ready codec N y n) (A i)) (B i) (timed (fees i) t))
    (done : ∀ y, y < 2*n → y ≡ (2^K)^N*v^(2^(j+1)) [MOD n] →
      Runs P out u (stack (ready codec N y n) (A j)) (B j) tree) :
    ∃ t, Runs P (ι (start K)) u (stack (ready codec N x n) (A 0)) (B 0) t ∧
      ∀ z, t.time z = tree.time z + (j+1)*LucasSweep.bill K N + ∑ i ∈ Finset.range j, fees i := by
  induction j generalizing tree with
  | zero =>
    refine ⟨_,one code hn ho hr hx rep (by simpa using done),?_⟩
    intro z; simp [timed_time]
  | succ j ih =>
    have tail : ∀ y, y < 2*n → y ≡ (2^K)^N*v^(2^(j+1)) [MOD n] →
        Runs P out u (stack (ready codec N y n) (A j)) (B j)
          (timed (fees j) (timed (LucasSweep.bill K N) tree)) := by
      intro y hy e
      apply step j (by omega) y hy e
      apply one code hn ho hr hy e
      intro z hz h
      apply done z hz
      rw [pow_succ 2 (j+1),pow_mul]
      exact h
    obtain ⟨t,run,time⟩ := ih (fun i hi => step i (by omega)) tail
    refine ⟨t,run,fun z => ?_⟩
    rw [time,timed_time,timed_time,Finset.sum_range_succ]
    ring

theorem too_many {b T : ℕ} (hb : 131072 ≤ b) (hc : c ≤ b) (hj : 902 ≤ j)
    (billable : j*LucasSweep.bill 16384 (limbs b 16384) ≤ T)
    (fee : Dispatch.fixed 16384 b + T + 1 ≤ CM.V b + c + WordScan.width b) : False := by
  have front := Dispatch.fixed_lower (by decide : 16384 ≤ 16384) (by omega : 8*16384 ≤ b)
  have up := CM.U_upper b
  have vu := CM.V_le_U b
  unfold WordScan.width at fee
  have high := (BitRace.Marked.MontGuard.layout (by decide : 16384 ≤ 16384)
    (by omega : 8*16384 ≤ b)).2.1
  have bound := Nat.pow_le_pow_left (show b ≤ 16384*limbs b 16384 by omega) 2
  rw [mul_pow] at bound
  have le := (Nat.mul_le_mul_right _ hj).trans billable
  rw [bill_eq] at le
  norm_num only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] at bound le
  omega

variable {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
    {ext : Mont.Ext 16384} {M : ℕ} {z : Bits}
    {J : Dispatch.Job e ext M S}

/-- 从真实入口接到指定的程序段。这里的栈内容与前缀开销均须给出。 -/
def Enters (J : Dispatch.Job e ext M S) (n : ℕ) (z : Bits) (s : S) (a b : Bits) (pre : ℕ) :=
  ∀ t, Runs J.L s [] a b t → Runs J.L J.q []
    (stack (Frame.ready e ext (limbs n.size 16384) n (Marked.base z)) []) [] (timed pre t)

theorem join {pre : ℕ} (live : Dispatch.reached 16384 M n z)
    (enter : Enters J n z s a b pre) (run : Runs J.L s [] a b tree) :
    J.steps n z+1 = tree.time []+pre := by
  have eq := congrArg (fun t : Tree => t.time []) (unique (J.run n z live) (enter _ run))
  simpa only [TwoTests.ticks_time,timed_time] using eq

variable {d : Codec 16384} {wire : Place 16384 → S} {pre : ℕ}

theorem observed_over {A B : ℕ → Bits} {fees : ℕ → ℕ} (hm : 131072 ≤ M)
    (live : Dispatch.reached 16384 M n z) (hc : c ≤ n.size) (many : 902 ≤ j+1)
    (width : N = limbs n.size 16384) (code : Wired J.L d wire out)
    (hx : x < 2*n) (rep : x ≡ (2^16384)^N*v [MOD n])
    (enter : Enters J n z (wire (start 16384)) (stack (ready d N x n) (A 0)) (B 0) pre)
    (step : ∀ i < j, ∀ y, y < 2*n → y ≡ (2^16384)^N*v^(2^(i+1)) [MOD n] →
      ∀ t, Runs J.L (wire (start 16384)) [] (stack (ready d N y n) (A (i+1))) (B (i+1)) t →
        Runs J.L out [] (stack (ready d N y n) (A i)) (B i) (timed (fees i) t))
    (done : ∀ y, y < 2*n → y ≡ (2^16384)^N*v^(2^(j+1)) [MOD n] →
      Runs J.L out [] (stack (ready d N y n) (A j)) (B j) tree) :
    ¬ J.Remaining n c := by
  subst N
  have hb := hm.trans live.1
  have hn := (BitRace.Marked.MontGuard.layout (by decide : 16384 ≤ 16384)
    (by omega : 8*16384 ≤ n.size)).1
  obtain ⟨t,run,time⟩ := observed code (by omega) live.2.1
    (fits (by decide) (by omega)) hx rep step done
  have hh := join live enter run
  rw [time] at hh
  have := tree.time_pos []
  exact fun ok => too_many hb hc many (by omega) (ok z live)

/-- 不在投影末段内部观察根时，直接复用第九轮控制带。 -/
theorem batch_over {gate : S} (hm : 131072 ≤ M) (live : Dispatch.reached 16384 M n z)
    (hc : c ≤ n.size) (many : 902 ≤ j+1)
    (width : N = limbs n.size 16384) (code : Wired J.L d wire gate)
    (hg : J.L gate = .getB (LucasSweep.choose (wire (start 16384)) out))
    (hx : x < 2*n) (rep : x ≡ (2^16384)^N*v [MOD n])
    (enter : Enters J n z (wire (start 16384)) (stack (ready d N x n) a)
      (LucasSweep.tape j b) pre)
    (done : ∀ y, y < 2*n → y ≡ (2^16384)^N*v^(2^(j+1)) [MOD n] →
      Runs J.L out [] (stack (ready d N y n) a) b tree) :
    ¬ J.Remaining n c := by
  subst N
  have hb := hm.trans live.1
  have hn := (BitRace.Marked.MontGuard.layout (by decide : 16384 ≤ 16384)
    (by omega : 8*16384 ≤ n.size)).1
  have run := LucasSweep.batch code hg (by omega) live.2.1 (fits (by decide) (by omega))
    hx rep done
  have hh := join live enter run
  rw [timed_time,LucasSweep.total,mul_add,mul_one] at hh
  exact fun ok => too_many hb hc many (by omega) (ok z live)

theorem late {r : ℕ} (hm : 131072 ≤ M) (hw : Odd r) (b : ℕ) :
    ∃ u z, M ≤ u ∧ b < (Escape.f u).size ∧ (Escape.f u).Coprime r ∧
      ¬ (Escape.f u).Prime ∧ gate (u+1) (2*u-1) = false ∧ LiveReuse.Bad M (Escape.f u) z ∧
      let k := loss (Escape.f u).size
      let y := (LiveReuse.value (Escape.f u) z : ZMod (Escape.f u))^Escape.exponent u k
      BitRace.ShortOrder.Prefix.Shift.rise y (k+1) = none ∧
        902 ≤ squares y (k+1) ∧ 902 ≤ u-k := by
  obtain ⟨u,z,hu,hb,cp,np,no,bad,hit,cnt⟩ := Escape.family hm hw (b+2^66)
  have high : 66 < (Escape.f u).size.size := Nat.lt_size.mpr (by omega)
  have room := (Escape.window (hm.trans hu) rfl).1
  refine ⟨u,z,hu,by omega,cp,np,no,bad,hit,?_,by omega⟩
  rw [cnt,loss];omega

end BitRace.Replay.Composite.CarryTrap.Clock
