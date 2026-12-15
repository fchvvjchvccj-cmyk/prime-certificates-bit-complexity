import LucasLoad
import BitRace.Replay.FocusDeadline

/-! 只保留模数轨的装载器。列模板由固定有限观察结果和列下标确定。
    高位只把模数补零，其他轨仍按实际列号生成。 -/
namespace BitRace.EF.Criterion.LucasTemplate

open BitRace.Replay Sweep MulDigit Mont
open LucasSweep (Full)
variable {K W D H : ℕ} {Q S : Type} {a b u : Bits} {tree : Tree}

abbrev Binary (K : ℕ) := Digit K ≃ Column K

theorem available (K : ℕ) : Nonempty (Binary K) := by
  apply Fintype.card_eq.mp
  have v : Fintype.card (Column K) = Fintype.card (Fin K → Bool) :=
    Fintype.card_congr (Equiv.vectorEquivFin Bool K)
  rw [v]
  simp [Digit]

abbrev LaneAt (K W : ℕ) := ℕ → Digit K → Column W

def render (f : LaneAt K W) : ℕ → ℕ → List (Column W)
  | 0,_ => []
  | j+1,n => f 0 (digit K n) :: render (fun i => f (i+1)) j (n/2^K)

theorem size (f : LaneAt K W) (j n : ℕ) : (render f j n).length = j := by
  induction j generalizing f n with
  | zero => rfl
  | succ j ih => simp [render,ih]

structure Table (Q : Type) (I K W : ℕ) where
  sample : Q
  step : Q → Column I → Q
  valid : Q → Bool
  lane : Q → LaneAt K W

variable (e : Full K) (d : Ext K) (c : Binary K) (T : Table Q (wide K) K W)

def strip (a : Column (wide K)) : Column K := c (BitRace.Frame.Watch.digitN e d a)

def spec (D H : ℕ) : LucasLoad.Spec Q (wide K) K W D H where
  digit := strip e d c
  start := T.sample
  step := T.step
  valid := T.valid
  low q i z := T.lane q i (c.symm z)
  high q := render (fun i => T.lane q (i+D)) H 0
  bound _ := (size _ _ _).le

private theorem split (f : LaneAt K W) (j h n x : ℕ) (hn : n < (2^K)^j) :
    ((BitRace.Frame.ready e d j n x).map (strip e d c)).mapIdx
      (fun i z => f i (c.symm z)) ++ render (fun i => f (i+j)) h 0 = render f (j+h) n := by
  induction j generalizing f n x with
  | zero =>
    simp only [pow_zero] at hn
    rw [show n = 0 by omega,zero_add]
    rfl
  | succ j ih =>
    have hs : n/2^K < (2^K)^j :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [← pow_succ])
    have hd : BitRace.Frame.ready e d (j+1) n x =
        d (e (lane K 0 0 n x 0),digit K x) :: BitRace.Frame.ready e d j (n/2^K) (x/2^K) := by
      unfold BitRace.Frame.ready
      rw [sheet_cons]
      simp
    rw [hd,List.map_cons,List.mapIdx_cons,List.cons_append,Nat.succ_add,render]
    simp only [strip,BitRace.Frame.Watch.digitN,Equiv.symm_apply_apply,lane,List.cons.injEq,true_and]
    exact ih (fun i => f (i+1)) _ _ hs

def key (l : List (Column (wide K))) := l.foldl T.step T.sample

theorem framed (H n x : ℕ) (hn : n < (2^K)^D) :
    LucasLoad.output (spec e d c T D H) (BitRace.Frame.ready e d D n x) =
      render (T.lane (key T (BitRace.Frame.ready e d D n x))) (D+H) n :=
  split e d c _ _ _ _ _ hn

/-- 换帧两段各付一次实际读写。临时模数轨为 K 位，向高端补列不经过 B 栈。 -/
def fee (K W D H : ℕ) := LucasLoad.price (wide K) K W D H

theorem formula (K W D H : ℕ) :
    fee K W D H = (wide K+1)*D + 2*(K+1)*D + (W+1)*(D+H) + 4 := by
  unfold fee LucasLoad.price LucasMove.price
  ring

variable (go : Q → S) (L : S → Cmd S)

theorem load {n x : ℕ} (hn : n < (2^K)^D)
    (valid : T.valid (key T (BitRace.Frame.ready e d D n x)) = true)
    (r : let q := key T (BitRace.Frame.ready e d D n x)
         Runs L (go q) u (stack (render (T.lane q) (D+H) n) a) b tree) :
    let p := spec e d c T D H
    Runs (LucasLoad.program p go L) (LucasLoad.entry p S) u
      (stack (BitRace.Frame.ready e d D n x) a) b (timed (fee K W D H) tree) := by
  let p := spec e d c T D H
  let l := BitRace.Frame.ready e d D n x
  have hl : l.length = D := sheet_length _ _ _ _ _ _ _ _ _
  have ht : (p.high (LucasLoad.key p l)).length = H := size _ _ _
  have aux := LucasLoad.passed (u := u) (a := a) (b := b) (tree := tree) p go L l hl valid
  rw [ht] at aux
  apply aux
  unfold p l
  rw [framed _ _ _ _ _ _ _ hn]
  exact r

end BitRace.EF.Criterion.LucasTemplate
