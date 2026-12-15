import BitRace.Replay.FrameShift

/-! Feed the word in chunks of K bits. Full chunks return to the reader.
An incomplete chunk, possibly empty, consumes the end marker and exits. -/
namespace BitRace.Frame
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

def appendChunk (x : ℕ) (w : Bits) := 2^w.length * x + val w.reverse

theorem append_assoc (x : ℕ) (a b : Bits) :
    appendChunk (appendChunk x a) b = appendChunk x (a++b) := by
  simp only [appendChunk,List.reverse_append,List.length_append,val_append,
    List.length_reverse,pow_add]
  ring

theorem from_word (x : ℕ) : appendChunk 0 x.bits.reverse = x := by
  simp [appendChunk,decode_bits]

structure FeedPC (K : ℕ) (S : Type) where
  read : Buffer K → S
  pass : Fin (K+1) → PC (Digit K) (wide K) → S
  exit : S

variable {K N n x : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    {P : S → Cmd S} {p : FeedPC K S} {u a b : Bits} {tree : Tree}

def span (K : ℕ) (l : Bits) : Fin (K+1) := ⟨min l.length K, by omega⟩
def beginFeed (p : FeedPC K S) := p.read (buf K [])
def send (p : FeedPC K S) (l : Bits) :=
  p.pass (span K l) (.enter false (digit K (val l.reverse)))

def push (p : FeedPC K S) (pre : Bits) (bit : Option Bool) :=
  match bit with
  | none => send p pre
  | some w => if (pre++[w]).length = K then send p (pre++[w]) else p.read (buf K (pre++[w]))

structure Feeder (P : S → Cmd S) (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (p : FeedPC K S) : Prop where
  get : ∀ pre, P (p.read pre) = .getB (push p pre.val)
  wired : ∀ j : Fin (K+1), Connected P (feed e d (2^j.val)) (p.pass j)
  next : ∀ j q, p.pass j (.done q) = if j.val = K then beginFeed p else p.exit

theorem send_run (h : Feeder P e d p) (l : Bits) (hl : l.length ≤ K)
    (r : Runs P (if l.length = K then beginFeed p else p.exit) u
      (stack (Sweep.flip (ready e d N n (appendChunk x l))) a) b tree) :
    Runs P (send p l) u (stack (Sweep.flip (ready e d N n x)) a) b
      (timed (cost (wide K) N) tree) := by
  have sr : (span K l).val = l.length := Nat.min_eq_left hl
  have lo := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  have fit : val l.reverse < 2^K := (val_lt _).trans_le (by simpa using lo)
  have out : (digit K (val l.reverse)).val = val l.reverse := Nat.mod_eq_of_lt fit
  unfold send
  apply shift_run (h.wired _) (h.next _) (by rw [sr]; exact lo)
  rwa [sr,out]

theorem read_full (h : Feeder P e d p) (pre l : Bits)
    (hl : pre.length+l.length = K) (ne : l ≠ []) (r : Runs P (send p (pre++l)) u a b tree) :
    Runs P (p.read (buf K pre)) u a (l++b) (timed l.length tree) := by
  induction l generalizing pre with
  | nil => contradiction
  | cons v l ih =>
    rw [List.length_cons] at hl
    rw [List.cons_append,List.length_cons,timed_succ]
    refine .getB (h.get _) ?_
    change Runs P (push p (buf K pre).val (some v)) u a (l++b) (timed l.length tree)
    rw [buf_val (by omega : pre.length ≤ K),push]
    rw [show pre++v::l = (pre++[v])++l by simp] at r
    have he : (pre++[v]).length = pre.length+1 := by simp
    by_cases empty : l = []
    · subst l
      simp only [List.length_nil] at hl
      rw [ite_eq_left (by omega : (pre++[v]).length = K)]
      rw [List.append_nil] at r
      exact r
    · have := List.length_pos_iff.mpr empty
      rw [ite_eq_right (by omega : (pre++[v]).length ≠ K)]
      exact ih (pre++[v]) (by omega) empty r

theorem read_last (h : Feeder P e d p) (pre l : Bits)
    (hl : pre.length+l.length < K) (r : Runs P (send p (pre++l)) u a [] tree) :
    Runs P (p.read (buf K pre)) u a l (timed (l.length+1) tree) := by
  induction l generalizing pre with
  | nil =>
    rw [List.length_nil,timed_succ]
    refine .getB (h.get _) ?_
    change Runs P (push p (buf K pre).val none) u a [] tree
    rw [List.length_nil] at hl
    rw [buf_val (by omega : pre.length ≤ K),push]
    rwa [List.append_nil] at r
  | cons v l ih =>
    rw [List.length_cons] at hl
    rw [List.length_cons,timed_succ]
    refine .getB (h.get _) ?_
    change Runs P (push p (buf K pre).val (some v)) u a l (timed (l.length+1) tree)
    have he : (pre++[v]).length = pre.length+1 := by simp
    rw [buf_val (by omega : pre.length ≤ K),push,ite_eq_right (by omega : (pre++[v]).length ≠ K)]
    exact ih (pre++[v]) (by omega) (by simpa using r)

def feedCost (K N j : ℕ) := j+1 + (j/K+1)*cost (wide K) N

theorem load_word (h : Feeder P e d p) (hk : 0 < K) (l : Bits)
    (r : Runs P p.exit u (stack (Sweep.flip (ready e d N n (appendChunk x l))) a) [] tree) :
    Runs P (beginFeed p) u (stack (Sweep.flip (ready e d N n x)) a) l
      (timed (feedCost K N l.length) tree) := by
  induction hl' : l.length using Nat.strong_induction_on generalizing l x with
  | ind k ih =>
    rw [← hl']
    by_cases tiny : l.length < K
    · have pass := send_run (b := []) (x := x) h l tiny.le
        (by rw [ite_eq_right tiny.ne]; exact r)
      rw [feedCost,Nat.div_eq_of_lt tiny,zero_add,one_mul,timed_add]
      exact read_last h [] l (by simpa using tiny) pass
    let f := l.take K
    let g := l.drop K
    have hf : f.length = K := by simp [f, Nat.min_eq_left (le_of_not_gt tiny)]
    have eq : l = f++g := (List.take_append_drop K l).symm
    have gl : g.length < l.length := by simp [g]; omega
    rw [eq,← append_assoc] at r
    have tail := ih g.length (by omega) g r rfl
    have pass := send_run (x := x) h f hf.le (by rw [ite_eq_left hf];exact tail)
    have fee : feedCost K N (f++g).length =
        f.length + (cost (wide K) N + feedCost K N g.length) := by
      rw [feedCost,feedCost,List.length_append,hf,add_comm K,Nat.add_div_right _ hk]
      rw [add_mul,one_mul]
      omega
    rw [eq,fee,timed_add,timed_add]
    exact read_full h [] f (by simpa using hf) (List.ne_nil_of_length_pos (by omega)) pass

end BitRace.Frame
