import tools.e3.WheelBits
import tools.e3.ReadyProfile

/-! 可以边写边删，无须同时存下所有批次。只统计确实发生的写入。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {A : Type} {e : MulDigit.Lane 16384 ≃ Column (MulDigit.width 16384)}
    {d : Mont.Ext 16384} {P : A → Cmd A} {q : A} {a u v : Bits} {T : Tree}

/-- 选择带为空。遇到未供给的选择位即止。 -/
def writes (P : A → Cmd A) : ℕ → A → Bits → Bits → Bits → Bits
  | 0,_,_,_,_ => []
  | i+1,q,w,u,v =>
    match P q with
    | .halt _ | .toss _ => []
    | .read j => writes P i (j w.head?) w.tail u v
    | .getA j => writes P i (j u.head?) w u.tail v
    | .getB j => writes P i (j v.head?) w u v.tail
    | .putA b j => b :: writes P i j w (b::u) v
    | .putB b j => b :: writes P i j w u (b::v)

theorem write_cost (hr : Runs P q a u v T) :
    (writes P (T.time []) q a u v).length+1 ≤ T.time [] := by
  induction hr with
  | halt h | toss h => simp [Tree.time,writes,h]
  | read h _ ih | getA h _ ih | getB h _ ih | putA h _ ih | putB h _ ih =>
    simp only [Tree.time,writes,h,List.length_cons]
    omega

def history (J : Dispatch.Job e d M A) (n : ℕ) (z : Bits) : Bits :=
  let a := stack (Frame.ready e d (limbs n.size 16384) n (Marked.base z)) []
  a ++ writes J.L (J.steps n z+1) J.q [] a []

theorem available (J : Dispatch.Job e d M A) (live : Dispatch.reached 16384 M n z) :
    (history J n z).length ≤ J.steps n z + ReadyProfile.height 16384 n.size := by
  have paid := write_cost (J.run n z live)
  rw [TwoTests.ticks_time] at paid
  unfold history
  rw [List.length_append,add_comm]
  apply Nat.add_le_add (by exact Nat.le_of_succ_le_succ paid)
  simp only [stack,List.length_append,List.length_cons,List.length_nil,
    layout_length,Frame.ready,Mont.sheet_length]
  exact le_rfl

def tape (xs : List ℕ) : Bits := xs.flatMap Nat.bits

theorem pack (xs : List ℕ) : xs.prod ≤ 2^(tape xs).length := by
  induction xs with
  | nil => simp [tape]
  | cons x xs ih =>
    have lt := Nat.lt_size_self x
    rw [← Nat.size_eq_bits_len] at lt
    rw [List.prod_cons,tape,List.flatMap_cons,List.length_append,pow_add]
    exact Nat.mul_le_mul lt.le ih

def Listed (J : Dispatch.Job e d M A) (n : ℕ) (z : Bits) :=
  ∃ xs : List ℕ, Covers n.size xs.prod ∧ (tape xs).Sublist (history J n z)

theorem compressed (hm : 131072 ≤ M) (J : Dispatch.Job e d M A)
    (live : Dispatch.reached 16384 M n z) (hc : c ≤ n.size)
    (ok : J.Remaining n c) (xs : List ℕ) (cover : Covers n.size xs.prod) :
    4*((history J n z).length+1) < 3*(tape xs).length := by
  have hb := hm.trans live.1
  have hsq : 131072^2 ≤ n.size^2 := Nat.pow_le_pow_left hb 2
  have low := bits hb
  have large := (Nat.le_of_dvd cover.1 (primorial_dvd cover)).trans (pack xs)
  have cap := Nat.size_le_size large
  rw [Nat.size_pow] at cap
  have := available J live
  have := ReadyProfile.budget hb hc (ok z live)
  omega

end BitRace.Replay.Composite.Early
