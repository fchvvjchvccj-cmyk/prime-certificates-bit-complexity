import RacePrefixSearch

/-! 单遍识别 b ≤ 3e，e 是低位开始的连续 1 数。
    A 完整保留输入，B 用一位代表 K 个配额，余数留在控制状态。
    入口没有随机位，后继接收干净的 B。 -/

namespace BitRace.PlusTrace.Route

open Replay EF.Criterion.Sweep

def ones : Bits → ℕ
  | true :: xs => ones xs + 1
  | _ => 0

def usePlus (x : Bits) := decide (x.length ≤ 3*ones x)
def cost (K : ℕ) (x : Bits) := 2*x.length + 2*(2*ones x/K) + 2

inductive State (K : ℕ) where
  | start
  | lead (i : Fin K)
  | add (i : Fin K)
  | mark (i : Fin K)
  | rest (i : Fin K)
  | save (i : Fin K) (v : Bool)
  | pop
  | drain
  | copy
  | keep (v : Bool)
  deriving Fintype

variable {K : ℕ} [NeZero K] {S : Type}

def idx (K : ℕ) [NeZero K] (v : ℕ) : Fin K := ⟨v%K,Nat.mod_lt _ (NeZero.pos K)⟩

def liftCmd : Cmd S → Cmd (State K ⊕ S)
  | .halt b => .halt b
  | .read j => .read (fun v => .inr (j v))
  | .toss j => .toss (fun v => .inr (j v))
  | .putA v q => .putA v (.inr q)
  | .getA j => .getA (fun v => .inr (j v))
  | .putB v q => .putB v (.inr q)
  | .getB j => .getB (fun v => .inr (j v))

def table (M : S → Cmd S) (q : Bool → S) : State K ⊕ S → Cmd (State K ⊕ S)
  | .inr s => liftCmd (M s)
  | .inl .start => .toss (fun _ => .inl (.lead (idx K 0)))
  | .inl (.lead i) => .read (fun
      | none => .inl .drain
      | some true => .inl (.add i)
      | some false => .inl (.save i false))
  | .inl (.add i) => .putA true (if i.val+2 < K then .inl (.lead (idx K (i.val+2)))
      else .inl (.mark (idx K (i.val+2))))
  | .inl (.mark i) => .putB true (.inl (.lead i))
  | .inl (.rest i) => .read (fun
      | none => .inl .drain
      | some v => .inl (.save i v))
  | .inl (.save i v) => .putA v (if i.val = 0 then .inl .pop
      else .inl (.rest (idx K (i.val-1))))
  | .inl .pop => .getB (fun
      | none => .inl .copy
      | some _ => .inl (.rest (idx K (K-1))))
  | .inl .drain => .getB (fun
      | none => .inr (q true)
      | some _ => .inl .drain)
  | .inl .copy => .read (fun
      | none => .inr (q false)
      | some v => .inl (.keep v))
  | .inl (.keep v) => .putA v (.inl .copy)

variable {M : S → Cmd S} {q : Bool → S} {t : Tree} {x a : Bits}

theorem embed {s : S} {b : Bits} (h : Runs M s x a b t) :
    Runs (table (K := K) M q) (.inr s) x a b t := by
  induction h with
  | halt h => exact .halt (by rw [table,h];rfl)
  | read h _ ih => exact .read (by rw [table,h];rfl) ih
  | toss h _ _ l r => exact .toss (by rw [table,h];rfl) l r
  | putA h _ ih => exact .putA (by rw [table,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h];rfl) ih

theorem drain (j : ℕ) (h : Runs M (q true) [] a [] t) :
    Runs (table (K := K) M q) (.inl .drain) [] a (List.replicate j true)
      (timed (j+1) t) := by
  induction j with
  | zero => exact .getB rfl (embed h)
  | succ j ih => rw [List.replicate_succ,timed_succ];exact .getB rfl ih

theorem copy (h : Runs M (q false) [] (x.reverse ++ a) [] t) :
    Runs (table (K := K) M q) (.inl .copy) x a [] (timed (2*x.length+1) t) := by
  induction x generalizing a with
  | nil => exact .read rfl (embed h)
  | cons v xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1 = 2*xs.length+1+1+1 by omega,
      timed_succ,timed_succ]
    exact .read rfl (.putA rfl (ih (a := v::a) (by simpa using h)))

theorem rest (v : ℕ) (h : Runs M (q (decide (x.length ≤ v))) [] (x.reverse ++ a) [] t) :
    Runs (table (K := K) M q) (.inl (.rest (idx K v))) x a (List.replicate (v/K) true)
      (timed (2*x.length+v/K+2) t) := by
  induction x generalizing v a with
  | nil =>
    simp at h
    rw [List.length_nil,mul_zero,zero_add,timed_succ]
    exact .read rfl (drain _ h)
  | cons u xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+v/K+2 = 2*xs.length+v/K+2+1+1 by omega,
      timed_succ,timed_succ]
    apply Runs.read rfl
    refine Runs.putA (K := table (K := K) M q) (s := .inl (.save (idx K v) u)) rfl ?_
    change Runs (table (K := K) M q) (if v%K = 0 then .inl .pop else .inl (.rest (idx K (v%K-1))))
      xs (u::a) _ _
    have hk := NeZero.pos K
    have he := Nat.mod_add_div v K
    have hm := Nat.mod_lt v hk
    by_cases hv : v = 0
    · subst v
      simp at h
      rw [Nat.zero_mod,ite_eq_left rfl,Nat.zero_div,List.replicate_zero,add_zero,timed_succ]
      exact .getB rfl (copy (a := u::a) (by simpa using h))
    have hn := ih (v-1) (a := u::a) (by
      simpa [show xs.length ≤ v-1 ↔ xs.length+1 ≤ v by omega] using h)
    split
    next hz =>
      have hq : 0 < v/K := by
        by_contra! hbad
        rw [Nat.eq_zero_of_le_zero hbad,mul_zero] at he
        omega
      have hkq := Nat.le_mul_of_pos_right K hq
      have hh : v-1 = (K-1)+K*(v/K-1) := by rw [Nat.mul_sub,mul_one];omega
      have hd : (v-1)/K = v/K-1 := by rw [hh,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt (by omega),zero_add]
      have hi : idx K (v-1) = idx K (K-1) := by
        apply Fin.ext
        simp only [idx,hh,Nat.add_mul_mod_self_left]
      rw [hd,hi] at hn
      have ht : List.replicate (v/K) true = true :: List.replicate (v/K-1) true := by
        conv => lhs;rw [← Nat.sub_add_cancel hq,List.replicate_succ]
      rw [ht,show 2*xs.length+v/K+2=2*xs.length+(v/K-1)+2+1 by omega,timed_succ]
      exact .getB rfl hn
    next hz =>
      have hh : v-1 = (v%K-1)+K*(v/K) := by omega
      have hd : (v-1)/K = v/K := by rw [hh,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt (by omega),zero_add]
      have hi : idx K (v-1) = idx K (v%K-1) := by
        apply Fin.ext
        simp only [idx,hh,Nat.add_mul_mod_self_left]
      rw [hd,hi] at hn
      exact hn

end BitRace.PlusTrace.Route
