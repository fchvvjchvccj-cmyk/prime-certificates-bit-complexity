import tools.e3.SemiprimeBill
import tools.e3.Balanced
import tools.e3.LucasLink
import BitRace.FixedFraction

/-! 从主仓 R0022 的 RaceBatchProfile 独立移植 Counts 至 cost。
    将非空初栈、任意末栈及末步约定接到 R0021 的精确时限。 -/
namespace BitRace.Replay.Composite.ReadyProfile

open BitRace.EF.Criterion BitRace.EF.Criterion.Mont BitRace.EF.Criterion.MulDigit
open BitRace.EF.Criterion.Sweep BitRace.Marked.MontGuard
open Semiprime LiveReuse Finset Classical
variable {S : Type} {M : S → Cmd S}

structure Counts where
  reads : ℕ
  coins : ℕ
  peak : ℕ
  last : ℕ

def stop (h : ℕ) : Counts := ⟨0,0,h,h⟩

def before (h r c : ℕ) (p : Counts) : Counts :=
  ⟨p.reads+r,p.coins+c,max h p.peak,p.last⟩

/-- 用执行树的时间作燃料。缺位时本次查询按终止步计。 -/
def scan (M : S → Cmd S) : ℕ → S → Bits → Bits → Bits → Bits → Counts
  | 0,_,_,a,b,_ => stop (a.length+b.length)
  | i+1,s,x,a,b,z =>
    let h := a.length+b.length
    match M s with
    | .halt _ => stop h
    | .toss j => match z with
      | [] => stop h
      | d::w => before h 0 1 (scan M i (j d) x a b w)
    | .read j => before h 1 0 (scan M i (j x.head?) x.tail a b z)
    | .getA j => before h 0 0 (scan M i (j a.head?) x a.tail b z)
    | .getB j => before h 0 0 (scan M i (j b.head?) x a b.tail z)
    | .putA v q => before h 0 0 (scan M i q x (v::a) b z)
    | .putB v q => before h 0 0 (scan M i q x a (v::b) z)

def Fits (h t : ℕ) (p : Counts) : Prop :=
  h ≤ p.peak ∧ p.last ≤ p.peak ∧
  2*p.peak+p.reads+p.coins+1 ≤ h+p.last+t

theorem start (h : ℕ) : Fits h 1 (stop h) := by simp [Fits,stop];omega

theorem step {h k r c t : ℕ} {p : Counts} (hp : Fits k t p)
    (h₁ : h+r+c ≤ k+1) (h₂ : k+r+c ≤ h+1) :
    Fits h (t+1) (before h r c p) := by
  simp only [Fits,before] at *
  omega

theorem cost {s : S} {x a b : Bits} {t : Tree}
    (hr : Runs M s x a b t) (z : Bits) :
    Fits (a.length+b.length) (t.time z) (scan M (t.time z) s x a b z) := by
  induction hr generalizing z with
  | halt h => simp only [Tree.time,scan,h];exact start _
  | toss h _ _ l r =>
    cases z with
    | nil => simp only [Tree.time,scan,h];exact start _
    | cons d w =>
      cases d
      · simp only [Tree.time,scan,h];exact step (l w) (by omega) (by omega)
      · simp only [Tree.time,scan,h];exact step (r w) (by omega) (by omega)
  | read h _ ih | getA h _ ih | getB h _ ih | putA h _ ih | putB h _ ih =>
    simp only [Tree.time,scan,h]
    apply step (ih z) <;> simp <;> omega

variable {K m n c t p q : ℕ} {z : Bits}
    {enc : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}

def height (K b : ℕ) := (5*K+2)*limbs b K+1

def profile (J : Dispatch.Job enc ext m S) (n : ℕ) (z : Bits) :=
  scan J.L (J.steps n z+1) J.q []
    (stack (Frame.ready enc ext (limbs n.size K) n (Marked.base z)) []) [] []

/-- 末步已由 ticks 的时间支付，故不再重复计入 steps。 -/
theorem frame (J : Dispatch.Job enc ext m S) (live : Dispatch.reached K m n z) :
    Fits (height K n.size) (J.steps n z+1) (profile J n z) := by
  have h := cost (J.run n z live) []
  rw [TwoTests.ticks_time] at h
  simp only [stack,List.length_append,List.length_cons,List.length_nil,
    layout_length,Frame.ready,sheet_length,Nat.add_zero] at h
  exact h

def expense (x : Counts) := x.peak+(x.peak-x.last)+x.reads+x.coins

theorem exact_limit (J : Dispatch.Job enc ext m S) (live : Dispatch.reached K m n z)
    (ok : J.Remaining n c) :
    Dispatch.fixed K n.size + expense (profile J n z) + 1 ≤
      CM.V n.size + c + WordScan.width n.size + height K n.size := by
  have ⟨_,_,h⟩ := frame J live
  have := ok z live
  unfold expense
  omega

/-- 固定前端已经吃掉足以覆盖初栈、线性误差和选择带的余量。 -/
theorem budget {b T : ℕ} (big : 131072 ≤ b) (hc : c ≤ b)
    (fee : Dispatch.fixed 16384 b + T + 1 ≤ CM.V b + c + WordScan.width b) :
    3*(T + height 16384 b) < 2*b^2 := by
  have hf := Dispatch.fixed_lower (by decide : 16384 ≤ 16384) (by omega : 8*16384 ≤ b)
  have hv := CM.V_le_U b
  have hu := CM.U_upper b
  have hq : 131072*b ≤ b^2 := by nlinarith
  unfold WordScan.width at fee
  unfold height limbs
  omega

variable {e : Lane 16384 ≃ Column (MulDigit.width 16384)} {d : Mont.Ext 16384}
    (J : Dispatch.Job e d m S)

theorem cap (hm : 131072 ≤ m) (hc : c ≤ n.size)
    (live : Dispatch.reached 16384 m n z) (ok : J.Remaining n c) :
    3*expense (profile J n z) < 2*n.size^2 ∧
      ((profile J n z).last = 0 → 3*(profile J n z).peak < n.size^2) := by
  have fee := budget (hm.trans live.1) hc (ok z live)
  have ⟨_,_,h⟩ := frame J live
  unfold expense
  omega

/-- 仅当具体实现的链下标和同路径写回费用成立时，排除精确剩余时限。 -/
theorem paid {i k : ℕ} {v : List ℕ} (hm : 131072 ≤ m) (hc : c ≤ n.size)
    (live : Dispatch.reached 16384 m n z) (hk : k ≤ 6) (hd : k ∣ n-1)
    (chain : Chain v) (at_i : v[i]? = some ((n-1)/k))
    (bill : n.size*(i-n.size/3) ≤ J.steps n z) : ¬ J.Remaining n c := by
  intro ok
  have hb := hm.trans live.1
  have len := short_length (by omega) hk hd chain at_i
  have len' : 2*n.size ≤ 3*(i-n.size/3)+12 := by omega
  have lo := Nat.mul_le_mul_left n.size len'
  have fee := budget hb hc (ok z live)
  have hh : 4*n.size ≤ height 16384 n.size := by unfold height limbs; omega
  nlinarith only [fee,lo,hh,bill]

/-- 两次模乘已装载时合并平方和乘回，其余阶段须从同一条运行拆出。 -/
def cubeBill (b : ℕ) :=
  let N := limbs b 16384
  2*((N+1)*((20*16384+8)*N+4))

theorem ledger {screen power compare move exit : ℕ} (live : Dispatch.reached 16384 m n z)
    (ok : J.Remaining n c)
    (costs : screen+power+compare+move+cubeBill n.size+exit ≤ J.steps n z) :
    Dispatch.fixed 16384 n.size + screen+power+compare+move+cubeBill n.size+exit+1 ≤
      CM.V n.size + c + WordScan.width n.size := by
  have := ok z live
  omega

noncomputable section

/-- 对筛选后的有限集合计数，筛选可读取整个合数和实际字。 -/
theorem intersect {D : Finset Bits} (sub : D ⊆ words n)
    (many : (skipped m n).card < D.card) : ∃ z ∈ D, Late m n z := by
  by_contra! h
  exact many.not_ge (card_le_card (show D ⊆ skipped m n from
    fun z hz => mem_filter.mpr ⟨sub hz,h z hz⟩))

theorem passing (hm : 131072 ≤ m) (ht : m ≤ t) (h : Semiprime.Balanced t p q)
    {D : Finset Bits} (sub : D ⊆ words (p*q))
    (pass : count (p*q) ≤ 2^(t/2)*D.card) :
    ∃ z ∈ D, Late m (p*q) z ∧
      (let x := (value (p*q) z)^((p*q-1)/6)%(p*q)
       x ≠ p*q-1 ∧ (x^2+1)%(p*q) ≠ x) ∧
      ∀ auth l,
        ShortOrder.Prefix.Reuse.test auth (p*q) (value (p*q) z) (2::l) =
          ⟨false,[(p*q-1)/2],[],none⟩ ∧
        LiftReuse.test auth (p*q) (value (p*q) z) l =
          ⟨false,[(p*q-1)/6],[],none⟩ := by
  have many : (skipped m (p*q)).card < D.card := by
    by_contra! small
    exact (h.rate hm ht).not_ge (pass.trans (Nat.mul_le_mul_left _ small))
  obtain ⟨z,hz,late⟩ := intersect sub many
  have hd : 6 ∣ p*q-1 := by have := h.mod12; omega
  exact ⟨z,hz,late,LucasLink.fallback hm late.1 hd,late.calls hm hd⟩

/-- 在这一合数上放行足够多的字，并在放行的迟拒字上产生以下任一开销，就不能达标。 -/
theorem obstruction (hm : 131072 ≤ m) (ht : m ≤ t) (h : Semiprime.Balanced t p q)
    {D : Finset Bits} (sub : D ⊆ words (p*q))
    (pass : count (p*q) ≤ 2^(t/2)*D.card) (hc : c ≤ (p*q).size)
    (heavy : ∀ z ∈ D, Late m (p*q) z →
      2*(p*q).size^2 ≤ 3*expense (profile J (p*q) z) ∨
      ∃ k i v, k ≤ 6 ∧ k ∣ p*q-1 ∧ Chain v ∧ v[i]? = some ((p*q-1)/k) ∧
        (p*q).size*(i-(p*q).size/3) ≤ J.steps (p*q) z) :
    ¬ J.Remaining (p*q) c := by
  obtain ⟨z,hz,late,_⟩ := passing hm ht h sub pass
  rcases heavy z hz late with peak | ⟨k,i,v,hk,hd,hv,hi,bill⟩
  · exact fun ok => peak.not_gt (cap J hm hc late.1.live ok).1
  · exact paid J hm hc late.1.live hk hd hv hi bill

end
end BitRace.Replay.Composite.ReadyProfile
