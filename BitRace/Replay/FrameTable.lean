import BitRace.Replay.FrameWord
import BitRace.Replay.FrameTurn
import BitRace.Replay.FrameBlocks

/-! A finite front end for any continuation expecting the raw Montgomery
word in both slots and a cleared second stack. No operation tape, spare
work stack, size oracle, or assumed multiline layout. -/
namespace BitRace.Frame
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {S : Type} {K : ℕ}

abbrev Fill (K : ℕ) := PC (Digit K) (wide K)
abbrev Board (K : ℕ) :=
  ReadPC K ⊕ Buffer K ⊕ (Fin (K+1) × Fill K) ⊕ Turn K

def reader (q : ReadPC K) : Board K ⊕ S := .inl (.inl q)
def get (w : Buffer K) : Board K ⊕ S := .inl (.inr (.inl w))
def normal (q : Turn K) : Board K ⊕ S := .inl (.inr (.inr (.inr q)))
def pass (j : Fin (K+1)) : Fill K → Board K ⊕ S
  | .done _ => if j.val = K then get (buf K []) else normal (.enter true false)
  | q => .inl (.inr (.inr (.inl (j,q))))

def ports (K : ℕ) : FeedPC K (Board K ⊕ S) where
  read := get
  pass := pass
  exit := normal (.enter true false)

def finish (s : S) : Turn K → Board K ⊕ S
  | .done _ => .inr s
  | q => normal q

def extend (K : ℕ) : Cmd S → Cmd (Board K ⊕ S)
  | .halt v => .halt v
  | .read j => .read (fun o => .inr (j o))
  | .toss j => .toss (fun v => .inr (j v))
  | .putA v q => .putA v (.inr q)
  | .putB v q => .putB v (.inr q)
  | .getA j => .getA (fun o => .inr (j o))
  | .getB j => .getB (fun o => .inr (j o))

def table (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (L : S → Cmd S) (s : S) : Board K ⊕ S → Cmd (Board K ⊕ S)
  | .inl (.inl r) => readCode e d reader (beginFeed (ports K)) r
  | .inl (.inr (.inl w)) => .getB (push (ports K) w.val)
  | .inl (.inr (.inr (.inl (j,q)))) => command (feed e d (2^j.val)) (pass j) q
  | .inl (.inr (.inr (.inr q))) => swapCmd (command (act (identityRule K)) (finish s) q)
  | .inr q => swapCmd (extend K (L q))

variable (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (L : S → Cmd S) (s : S)

theorem reader_ok : Reader (table e d L s) e d reader (beginFeed (ports K)) := fun _ => rfl

theorem feed_ok : Feeder (table e d L s) e d (ports K) := by
  refine ⟨fun _ => rfl,?_,fun _ _ => rfl⟩
  intro j q h
  cases q with
  | done w => exact (h w rfl).elim
  | _ => rfl

theorem turn_ok :
    Connected (mirror (table e d L s)) (act (identityRule K)) (finish s) := by
  intro q h
  have aux (q : Turn K) : mirror (table e d L s) (normal q) =
      command (act (identityRule K)) (finish s) q := by
    change swapCmd (swapCmd (command (act (identityRule K)) (finish s) q)) = _
    cases command (act (identityRule K)) (finish s) q <;> rfl
  cases q with
  | done w => exact (h w rfl).elim
  | _ => apply aux

theorem resume {q : S} {u a b : Bits} {tree : Tree} (r : Runs L q u a b tree) :
    Runs (mirror (table e d L s)) (.inr q) u a b tree := by
  have aux (q : S) : mirror (table e d L s) (.inr q) = extend K (L q) := by
    change swapCmd (swapCmd (extend K (L q))) = _
    cases extend K (L q) <;> rfl
  induction r with
  | halt h => exact .halt (by rw [aux,h];rfl)
  | read h _ ih => exact .read (by rw [aux,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [aux,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [aux,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [aux,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [aux,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [aux,h];rfl) ih

def cost (K n x : ℕ) :=
  let N := Marked.MontGuard.limbs n.size K
  packCost K n + (feedCost K N x.size + turnCost K N)

theorem load {n x : ℕ} {u : Bits} {tree : Tree} (hk : 0 < K)
    (r : Runs L s u
      (stack (ready e d (Marked.MontGuard.limbs n.size K) n x) []) [] tree) :
    Runs (table e d L s) (reader .sep) u n.bits.reverse x.bits.reverse
      (timed (cost K n x) tree) := by
  let N := Marked.MontGuard.limbs n.size K
  have turned : Runs (table e d L s) (ports K).exit u
      (stack (Sweep.flip (ready e d N n x)) []) [] (timed (turnCost K N) tree) :=
    turn (turn_ok e d L s) (exit := .inr s) rfl (resume e d L s r)
  have fill := load_word (n := n) (x := 0) (N := N) (feed_ok e d L s) hk x.bits.reverse
    (by rw [from_word]; exact turned)
  rw [List.length_reverse,Nat.size_eq_bits_len] at fill
  simp only [cost,timed_add]
  exact pack_modulus (reader_ok e d L s) hk n fill

theorem finite [Fintype S] : Nonempty (Fintype (Board K ⊕ S)) := ⟨inferInstance⟩

end BitRace.Frame
