import RaceBatchMemory

/-! 任意重放表和任意选择串的栈高下界。停机时无需清栈，
    只对从峰值实际下降的部分收费。 -/
namespace BitRace.PlusTrace.Batch.Profile
open Replay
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

def stats (P : Plan S) (n : ℕ) (z : Bits) :=
  scan P.K ((P.tree n).time z) P.start n.bits [] [] z

theorem plan (P : Plan S) (n : ℕ) (z : Bits) :
    let p := stats P n z
    p.peak+p.reads+p.coins+1 ≤ (P.tree n).time z ∧
    2*p.peak+p.reads+p.coins+1 ≤ p.last+(P.tree n).time z := by
  have h : Fits 0 ((P.tree n).time z) (stats P n z) := cost (P.runs n) z
  unfold Fits at h
  dsimp only
  omega

theorem necessary (P : Plan S) (n : ℕ) (z : Bits) (h : VerifyAll P.tree n.size)
    (hz : z ∈ (P.tree n).leaves) :
    let p := stats P n z
    p.peak+p.reads+p.coins+2 < CM.V n.size ∧
    2*p.peak+p.reads+p.coins+2 < p.last+CM.V n.size := by
  have ht := h n rfl z hz
  have hp := plan P n z
  dsimp only at hp ⊢
  omega

def charge (p : Counts) := p.peak+(p.peak-p.last)+p.reads+p.coins+1

theorem charged (P : Plan S) (n : ℕ) (z : Bits) :
    charge (stats P n z) ≤ (P.tree n).time z := by
  have hp := plan P n z
  dsimp only at hp
  unfold charge
  omega

theorem verifier (P : Plan S) (n : ℕ) (z : Bits)
    (limit : (P.tree n).time z + 1 < CM.V n.size) :
    3*(charge (stats P n z)+1) < 2*n.size^2+24*n.size := by
  have := (lt_of_le_of_lt (Nat.add_le_add_right (charged P n z) 1) limit).trans_le
    (CM.V_le_U _)
  have := CM.U_upper n.size
  omega

theorem clean (P : Plan S) (n : ℕ) (z : Bits)
    (limit : (P.tree n).time z + 1 < CM.V n.size) (empty : (stats P n z).last=0) :
    3*(stats P n z).peak+3 < n.size^2+12*n.size := by
  have ht := verifier P n z limit
  rw [charge,empty,Nat.sub_zero] at ht
  omega

/-- 对所有成功叶和失败叶一起计费，右侧只用成功质量。 -/
theorem retries (P : Plan S) (n b : ℕ) (limit : (P.tree n).Pays b) :
    (P.tree n).leaves.sum (fun z =>
      weight z * ((charge (stats P n z)+z.length : ℕ) : ℚ)) <
      (CM.U b : ℚ)*(P.tree n).mass := by
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) limit
  intro z _
  have hw : 0 ≤ weight z := by unfold weight;positivity
  apply mul_le_mul_of_nonneg_left _ hw
  exact_mod_cast Nat.add_le_add_right (charged P n z) z.length

end BitRace.PlusTrace.Batch.Profile
