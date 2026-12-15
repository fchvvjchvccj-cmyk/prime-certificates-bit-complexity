import BitRace.Replay.FocusWord
import BitRace.Replay.FrameWatch

/-! 把改写合入第一次平方前的原有整理。模数和字低块来自同一首列。
    常驻值与两个操作数必须同时替换，不改变其余列。 -/

namespace BitRace.Focus
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Marked.MontGuard

variable {K n N x y g : ℕ} {z a b u : Bits} {S : Type} {tree : Tree}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K} {L : S → Cmd S}


def first (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (F : Rewrite K) : Rule Bool (wide K) := fun start c =>
  if start then
    let (l,v) := d.symm c
    let m := (e.symm l).2.2.1
    let t := F.patch m v
    (false,d (e (t,t,m,0,true),t))
  else Mont.setRule e d false false c

theorem tail (F : Rewrite K) (cs : List (Column (wide K))) :
    walk (first e d F) false cs = walk (setRule e d false) false cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have off : (setRule e d false false c).1 = false := rfl
    simp only [walk,show first e d F false c = setRule e d false false c from rfl,off,ih]

theorem aligned (F : Rewrite K) (len : F.need ≤ z.length) (hN : 0<N) :
    (walk (first e d F) true (Frame.ready e d N n (Marked.base z))).2 =
      sheet e d N (Marked.base (F.word n z)) (Marked.base (F.word n z)) n 0 1
        (Marked.base (F.word n z)) := by
  cases N with
  | zero => omega
  | succ N =>
    have low := F.small n z len
    have high := F.high n z len
    have hd : digit K 0 = 0 := Fin.ext (Nat.zero_mod _)
    let x := Marked.base z
    let y := Marked.base (F.word n z)
    have head : first e d F true (d (e (lane K 0 0 n x 0), digit K x)) =
        (false,d (e (lane K y y n 0 1),digit K y)) := by
      simp [first,lane,x,y,low,hd]
    dsimp only [x,y] at head
    simp only [Frame.ready,sheet_cons,walk,head,Nat.zero_div,tail,Mont.aligned,
      Bool.toNat_false,high,operand,Bool.false_eq_true,↓reduceIte]

theorem entry (F : Rewrite K) (len : F.need ≤ z.length) (hN : 0<N) {s : S}
    (next : Runs L s u (stack (sheet e d N (Marked.base (F.word n z))
      (Marked.base (F.word n z)) n 0 1 (Marked.base (F.word n z))) a) b tree) :
    Runs (Frame.Watch.table (act (first e d F)) (fun _ => s) L)
      (.inl (launch K)) u (stack (Frame.ready e d N n (Marked.base z)) a) b
      (timed (Sweep.cost (wide K) N) tree) := by
  have h := Frame.Watch.execute (first e d F) (fun _ => s) (L := L) true
    (Frame.ready e d N n (Marked.base z)) (u := u) (a := a) (b := b) (tree := tree)
  rw [aligned F len hN] at h
  simp only [Frame.ready,sheet_length] at h
  exact h next

end BitRace.Focus
