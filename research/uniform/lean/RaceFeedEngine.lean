import RaceFeedOffset

/-! 一次读 B 栈恰好一列，随后的去回扫描在 B 的剩余输入上方进行。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)
namespace Stream
open LucasSweep (bits Codec ready boot)

open Hardware (Flags accept)

variable {K N x n : ℕ} (d : Codec K)

def watch (c : Column3 K) (s : Flags) :=
  let (x,n,_,_) := d.symm c
  (decide (x.val=0) && s.1,decide (x=n) && s.2)

theorem classify (e : Full K) (hn : 0<n) (hR : 4*n≤(2^K)^N) (hx : x<2*n) :
    Hardware.accept ((ready d N x n).foldr (watch d) Hardware.init)=decide ((x:ZMod n)≠0) := by
  obtain ⟨w⟩ := Hardware.codecs K
  have eq (j z p : ℕ) :
      (ready d j z p).foldr (watch d) Hardware.init=
      (rows e j 0 0 p z 0).foldr (Narrow.observe e) Hardware.init := by
    induction j generalizing z p with
    | zero => rfl
    | succ j ih =>
      simp only [ready,rows,List.foldr_cons,ih,Nat.zero_div,watch,Narrow.observe,lane,
        Equiv.symm_apply_apply]
  have h := Hardware.verdict e w hn hR hx 0 0 0
  simp only [Hardware.entry,Hardware.frame,Mont.frame,pow_zero,Nat.div_one,Mont.running] at h
  have lx : x<(2^K)^N := by omega
  have ln : n<(2^K)^N := by omega
  rw [Hardware.flags e w lx ln] at h
  rw [eq,Narrow.flags e lx ln,h]

abbrev Slot (K : ℕ) := PC ((Debt × Mont.State K) × Flags) (bits K)
abbrev Reader (K : ℕ) := Option (Buffer (bits K))
abbrev State (K : ℕ) := (Debt × Debt × Bool × Reader K) ⊕ (Debt × Slot K) ⊕ Bool ⊕ Bool

def scan (b : Debt) : Slot K → State K
  | .done ((_,q),s) => if q.mark then .inr (.inr (.inl (Hardware.accept s))) else .inl (b,none,false,none)
  | p => .inr (.inl (b,p))

def head (b a : Debt) (j : Bool) (c : Column3 K) : State K :=
  let (x,n,_,_) := d.symm c
  let v := changeDigit x n b
  scan v.1 (.enter false ((a,boot j v.2),Hardware.init))

def readAt (K : ℕ) (b a : Debt) (j : Bool) (l : Buffer (bits K)) : State K := .inl (b,a,j,some l)

def machine : State K → Cmd (State K)
  | .inl (b,a,j,none) => .getB (fun _ => Single.pick (readAt K b a j) (head d b a j) [])
  | .inl (b,a,j,some l) => Single.read true (readAt K b a j) (head d b a j) l
  | .inr (.inl (b,p)) => command (attach (layer d) (watch d)) (scan b) p
  | .inr (.inr (.inl v)) => .getB (fun _ => .inr (.inr (.inr v)))
  | .inr (.inr (.inr v)) => .halt v

theorem connected (b : Debt) : Connected (machine d) (attach (layer d) (watch d)) (scan b) := by
  intro p hp
  cases p with
  | done s => exact (hp s rfl).elim
  | _ => rfl

theorem fetch {u a b : Bits} {tree : Replay.Tree} (s r : Debt) (j : Bool) (c : Column3 K)
    (h : Runs (machine d) (head d s r j c) u a b tree) :
    Runs (machine d) (.inl (s,r,j,none)) u a (true::(c.val++b))
      (timed (bits K+1) tree) := by
  rw [timed_succ]
  apply Runs.getB (j:=fun _ => Single.pick (readAt K s r j) (head d s r j) []) rfl
  have he : ∀ l, machine d (readAt K s r j l)=Single.read true (readAt K s r j) (head d s r j) l :=
    fun _ => rfl
  exact Single.take (a:=b) (b:=a) (u:=u) (tree:=tree) he c h

end Stream
end BitRace.OrbitEnd.Feed
