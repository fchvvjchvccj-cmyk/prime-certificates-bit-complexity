import BitRace.Replay.FactorRound
import BitRace.Replay.FrameWatch

/-! 分块赋值控制表。整除时继续，不整除时控制器根据末余数与固定块
    的最大公因数选出最后一个除数。只有有限状态，不读取指令带或选择位。 -/

namespace BitRace.Frame.Factor
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x y n t X : ℕ} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

abbrev Place (K : ℕ) := Sweep.PC (Reg K) (wide K)

def residue (D z : Digit K) : Digit K := digit K (Nat.gcd D.val z.val)

def follow (v : Reg K) : Reg K :=
  if v.2 = 0 then repeatAt v.1.den else partialAt (residue v.1.den v.2)

/-- 首轮和后续轮共享一张表。末轮后可将最后一个小因子留给后继状态。 -/
def loc {S : Type} (exit : Digit K → S) : Place K → Place K ⊕ S
  | .done v => if v.1.mode = .last then .inr (exit v.1.den)
      else .inl (.enter false (follow v))
  | s => .inl s

def table {S : Type} (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (exit : Digit K → S) (L : S → Cmd S) : Place K ⊕ S → Cmd (Place K ⊕ S)
  | .inl s => command (runrule e d) (loc exit) s
  | .inr q => Watch.lift (L q)

variable {S : Type} (exit : Digit K → S) (L : S → Cmd S)
  {u a b : Bits} {tree : Tree}

theorem connected : Connected (table e d exit L) (runrule e d) (loc exit) := by
  intro s h
  cases s with
  | done v => exact (h v rfl).elim
  | _ => rfl

theorem resume {s : S} (r : Runs L s u a b tree) :
    Runs (table e d exit L) (.inr s) u a b tree := by
  induction r with
  | halt h => exact .halt (by rw [table,h];rfl)
  | read h _ ih => exact .read (by rw [table,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [table,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [table,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h];rfl) ih

theorem around {v w : Reg K} {A B : List (Row K)} (len : A.length = N)
    (h : both (runrule e d) v A = (w,B))
    (r : Runs (table e d exit L) (loc exit (.done w)) u (stack B a) b tree) :
    Runs (table e d exit L) (loc exit (.enter false v)) u (stack A a) b
      (timed (Sweep.cost (wide K) N) tree) := by
  rw [← len]
  apply both_runs (connected exit L) (q := v)
  rwa [h]

theorem again {D : Digit K} {m : Mode} (notlast : m ≠ .last)
    (dv : D.val ∣ x) :
    loc exit (.done (done m D x)) = loc exit (.enter false (repeatAt D)) := by
  have eq : digit K (x%D.val) = 0 := by
    rw [Nat.mod_eq_zero_of_dvd dv]
    exact Fin.ext (Nat.zero_mod _)
  simp [loc,done,notlast,follow,eq]

theorem finish {D : Digit K} {m : Mode} (notlast : m ≠ .last)
    (rem : ¬ D.val ∣ x) (h : 0 < D.val) :
    loc exit (.done (done m D x)) =
      loc exit (.enter false (partialAt (digit K (Nat.gcd D.val x)))) := by
  have he : (digit K (x%D.val)).val = x%D.val :=
    Nat.mod_eq_of_lt ((Nat.mod_lt _ h).trans D.isLt)
  have ne : digit K (x%D.val) ≠ 0 := by
    intro z
    exact rem (Nat.dvd_of_mod_eq_zero (by rw [← he,z,Fin.val_zero]))
  simp only [loc,done,notlast,↓reduceIte,follow,ne,residue,he]
  rw [Nat.gcd_rec D.val x,Nat.gcd_comm (x%D.val)]

theorem output {D m : Digit K} (hm : 0 < m.val)
    (fit : m.val*t < (2^K)^N) (top : x < (2^K)^N)
    (r : Runs L (exit m) u (stack (candidate e d N n X x (m.val*t) m) a) b tree) :
    Runs (table e d exit L) (loc exit (.enter false (partialAt m))) u
      (stack (candidate e d N n X x t D) a) b (timed (Sweep.cost (wide K) N) tree) := by
  exact around exit L (sheet_length ..) (last_cycle e d hm fit top D n X) (resume exit L r)

end BitRace.Frame.Factor
