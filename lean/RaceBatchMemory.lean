import RaceBatchReplay

/-! 从真实指令证明空间下界。读完输入后的无分叉后端只要曾在两栈
    同时存下至少 k 位数据，就必须支付把栈高从 b 增加到 k 的费用。 -/
namespace BitRace.PlusTrace.Batch.Memory
open Replay Replay.TwoTests

variable {S : Type} {M : S → Cmd S}

/-- 无额外随机位时，记录执行至多 i 步后的总栈高。停机及缺位时保持栈高。 -/
def cells (M : S → Cmd S) : ℕ → S → Bits → Bits → Bits → ℕ
  | 0,_,_,a,b => a.length+b.length
  | i+1,s,x,a,b =>
    match M s with
    | .halt _ | .toss _ => a.length+b.length
    | .read j => cells M i (j x.head?) x.tail a b
    | .getA j => cells M i (j a.head?) x a.tail b
    | .getB j => cells M i (j b.head?) x a b.tail
    | .putA v q => cells M i q x (v::a) b
    | .putB v q => cells M i q x a (v::b)

theorem bound {s : S} {x a b : Bits} {t : Tree}
    (h : Runs M s x a b t) (i : ℕ) :
    cells M i s x a b ≤ a.length+b.length+t.time [] := by
  induction h generalizing i with
  | halt h => cases i <;> simp [cells,h]
  | toss h _ _ _ _ => cases i <;> simp [cells,h]
  | read h _ ih | getA h _ ih | getB h _ ih | putA h _ ih | putB h _ ih =>
    cases i with
    | zero => simp [cells]
    | succ i =>
      have hh := ih i
      try simp only [List.length_cons,List.length_tail] at hh
      simp only [cells,h,Tree.time]
      omega

theorem duration (m : ℕ) (v : Bool) : (ticks m v).time [] = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ticks,Tree.time,ih]

theorem missed (B : Gate.Core S) {n : ℕ} (hl : Late n)
    (peak : ∃ i, width n.size ≤ cells B.code i B.entry [] n.bits.reverse [])
    (d : Bool) (z : Bits) :
    CM.V n.size < (B.tree n).time (d::z)+1 ∧
    CM.U n.size < (B.tree n).cost [d] := by
  obtain ⟨h,hb,_,_⟩ := hl
  have hd : Gate.direct n=none := by
    simp [Gate.direct,show ¬n<4 by omega,show n%2≠0 by omega,show n%3≠0 by omega]
  obtain ⟨i,hi⟩ := peak
  have hv := (wide _ hb).trans_le (hi.trans (bound (B.trace n hd) i))
  simp only [List.length_reverse,Nat.size_eq_bits_len,List.length_nil,add_zero,duration] at hv
  have ht : CM.U n.size < B.work n := by nlinarith [CM.U_upper n.size]
  have hx := (CM.V_le_U _).trans_lt ht
  rw [(B.full n d z).1,(B.full n d z).2,Gate.Core.spent,hd,ite_eq_left rfl]
  omega

end BitRace.PlusTrace.Batch.Memory
