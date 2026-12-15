import BitRace.Replay.StretchPairedSpout

/-!
Mount a binary exponent directly from an existing ordinary frame. The
machine knows the fixed constants K and d, never J or n. The first
physical pass discards d low bits and each subsequent pass keeps all
bits. The last marker starts a real restore pass before entering EF51.
The original input and both stack tails survive the whole computation.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Mount

open Gearbox Replay

variable {K J i j n d r : ℕ} {S T : Type} {C : S → Cmd S} {exit : S}
  {w p a b : Bits} {tree : Tree} {e : Wire K} {f : Spout.Site K → S}

def strip (K i j n r : ℕ) := (Pickup.field (K*j) (n/(2^K)^i)).drop r

theorem cut (le : r≤K) (i j n : ℕ) :
    strip K i (j+1) n r=Spout.chunk K i n r ++ strip K (i+1) j n 0 := by
  have size : r≤(Pickup.field K (n/(2^K)^i)).length := by rw [Pickup.length];exact le
  rw [strip,strip,Spout.chunk,Nat.mul_succ K j,Nat.add_comm (K*j) K,Pickup.join,
    List.drop_append_of_le_length size,List.drop_zero,Nat.div_div_eq_div_mul,pow_succ (2^K) i]

theorem empty (K i n : ℕ) : strip K i 0 n 0=[] := by
  rw [strip,Nat.mul_zero,Pickup.field,List.drop_zero]

def charge (K J j r : ℕ) := (j+1)*ReadSigns.cost K J+2*(K*j-r)

theorem tick (le : r≤K) (J j : ℕ) :
    charge K J (j+1) r=ReadSigns.cost K J+2*(K-r)+charge K J j 0 := by
  rw [charge,charge,Nat.succ_mul (j+1),Nat.mul_succ K j]
  omega

theorem rewind (K J : ℕ) : charge K J 0 0=ReadSigns.cost K J := by simp [charge]

theorem loop (h : Spout.Linked C e d f exit) (ok : d≤K)
    (live : 0<j) (time : i+j=J) (init : Bool) (x y z n t : ℕ)
    (out : Runs C exit w (stack (rows e J x y z n t 1) p)
      (Spout.emit (strip K i j n (Spout.skip d init)) b) tree) :
    Runs C (Spout.start f (some init)) w (stack (rows e J x y z n t (2^i)) p) b
      (timed (charge K J j (Spout.skip d init)) tree) := by
  induction j generalizing i init b with
  | zero => omega
  | succ j ih =>
    have le : Spout.skip d init≤K := by unfold Spout.skip; split <;> omega
    have active : i<J := by omega
    rw [cut le,Spout.append] at out
    rw [tick le,timed_add]
    apply Spout.transfer h active init x y z n t
    rw [Spout.follow]
    by_cases done : j=0
    · rw [ite_eq_left ((Lathe.stop active).mpr (by omega)),done,show i+1=J by omega,rewind]
      rw [done,empty,Spout.emit] at out
      exact Spout.restore h (by omega) x y z n t out
    rw [ite_eq_right (mt (Lathe.stop active).mp (by omega))]
    exact ih (i:=i+1) (init:=false) (by omega) (by omega) out

def keys (K J n d : ℕ) := (Pickup.field (K*J-d) (n/2^d)).reverse

theorem made (ok : d≤K) (pos : 0<J) (n : ℕ) (b : Bits) :
    Spout.emit (strip K 0 J n (Spout.skip d true)) (false::b)=BinaryRun.tape (keys K J n d) b := by
  have le := ok.trans (Nat.le_mul_of_pos_right K pos)
  change Spout.emit (strip K 0 J n d) (BinaryRun.tape [] b)=_
  rw [Spout.ending,List.append_nil,strip,pow_zero,Nat.div_one,Pickup.drop n le,keys]

theorem load (h : Spout.Linked C e d f exit) (ok : d≤K) (pos : 0<J)
    (x y z n t : ℕ)
    (out : Runs C exit w (stack (rows e J x y z n t 1) p) (BinaryRun.tape (keys K J n d) b) tree) :
    Runs C (f (.inl ())) w (stack (rows e J x y z n t 1) p) b
      (timed (charge K J J d+1) tree) := by
  rw [← made ok pos n b] at out
  have v := loop h ok pos (Nat.zero_add J) true x y z n t out
  rw [pow_zero] at v
  rw [timed_succ]
  exact .putB (by rw [h,Spout.instr]) v

theorem size (K J n d : ℕ) : (keys K J n d).length=K*J-d := by
  rw [keys,List.length_reverse,Pickup.length]

theorem quotient (odd : n%2=1) (pd : 0<d) : n/2^d=(n-1)/2^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pd.ne'
  rw [pow_succ',← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
    show n/2=(n-1)/2 by omega]

theorem result (ok : d≤K) (pos : 0<J) (fit : n<(2^K)^J) (y : ZMod n) :
    (keys K J n d).foldl (BinaryRun.update y) 1=y^(n/2^d) := by
  have le := ok.trans (Nat.le_mul_of_pos_right K pos)
  apply Pickup.folded
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr
  rw [← pow_add,Nat.sub_add_cancel le,pow_mul]
  exact fit

theorem inheritRun {s : S} {D : T → Cmd T} {g : S → T}
    (link : ∀ i, D (g i)=embed g (C i)) (out : Runs C s w a b tree) :
    Runs D (g s) w a b tree := by
  induction out with
  | halt h => exact .halt (by rw [link,h];rfl)
  | read h _ ih => exact .read (by rw [link,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [link,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [link,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [link,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [link,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [link,h];rfl) ih

abbrev Place (K : ℕ) (S : Type) := Spout.Site K ⊕ BinaryRun.Small K ⊕ S

def code (e : Wire K) (d : ℕ) (C : S → Cmd S) (exit : S) : Place K S → Cmd (Place K S)
  | .inl i => Spout.instr e d Sum.inl (.inr (.inl (.inl false))) i
  | .inr i => embed Sum.inr (BinaryRun.code e C exit i)

def total (K J n d : ℕ) := charge K J J d+1+BinaryRun.fee K J (keys K J n d)

theorem power [NeZero n] (hk : 0<K) (ok : d≤K) (pos : 0<J) (fit : n<(2^K)^J) (y : ZMod n)
    (out : Runs C exit w (stack (Sextet.row e J (y^(n/2^d)) y) p) b tree) :
    Runs (code e d C exit) (.inl (.inl ())) w (stack (Sextet.row e J 1 y) p) b
      (timed (total K J n d) tree) := by
  have pre : Spout.Linked (code e d C exit) e d Sum.inl (.inr (.inl (.inl false))) :=
    fun _ => rfl
  have post : BinaryRun.Linked (BinaryRun.program e C exit) e Sum.inl (.inr exit) :=
    fun _ => rfl
  rw [← result ok pos fit y] at out
  have v := BinaryRun.drive post hk pos fit (keys K J n d) (1 : ZMod n) y (BinaryRun.outer out)
  have ready : (BinaryRun.lens K S).ok
      (Sum.inl (Sum.inl false) : BinaryRun.Place K ⊕ S) := True.intro
  have u := Prune.simulate (BinaryRun.lens K S) (BinaryRun.stable e C exit) ready v
  have incl : ∀ i, code e d C exit (.inr i)=embed Sum.inr (BinaryRun.code e C exit i) :=
    fun _ => rfl
  rw [total,timed_add]
  exact load pre ok pos (1 : ZMod n).val y.val 1 n 0 (inheritRun incl u)

theorem finite (K : ℕ) [Fintype S] : Nonempty (Fintype (Place K S)) := by
  obtain ⟨h⟩ := Spout.finite K
  exact ⟨inferInstance⟩

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Mount
