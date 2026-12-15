import LucasRegister
import LucasMove

/-! 从标准帧读入全部列，按位消费控制带或使用已固定的整段转移，
最后按原位序交付到指定栈。 -/
namespace BitRace.EF.Criterion.LucasResident
open BitRace.Replay Sweep LucasSweep LucasRegister
open LucasWatch (Verdict used flags)
open LucasTrie (Seed seed frame)
open LucasCache (span)
variable {K N x n v t : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

abbrev Aux (K N t : ℕ) (S : Type) := Reg K N ⊕ (Bool × Seed K N) ⊕ Fin (t+1) ⊕ S
abbrev Addr (K N t : ℕ) (S : Type) := LucasTrie.Addr K N (Aux K N t S)
def mid (q : Aux K N t S) : Addr K N t S := .inr (.inr q)
def jump (s : S) : Addr K N t S := mid (.inr (.inr (.inr s)))
def port (exit : Verdict → S) (f : Verdict) : Aux K N t S := .inr (.inr (.inr (exit f)))

noncomputable section
variable (d : Codec K) (exit : Verdict → S) (dst : Bool) (fixed : Bool)
    (next : S → Cmd (Addr K N t S))

def send (s : Seed K N) : Addr K N t S :=
  LucasTrie.emit d (port exit) (sign d s) (frame d s).reverse

def finish (s : Seed K N) : Addr K N t S :=
  if dst then mid (.inr (.inl (false,s))) else send d exit s

def start (s : Seed K N) : Addr K N t S :=
  if fixed then finish d exit dst (iterate d (t+1) (false,s)).2 else mid (.inl (false,s))

def beginAt : Addr K N t S := LucasTrie.load d (start d exit dst fixed) []

def slot (i : ℕ) : Addr K N t S :=
  if h : i < t+1 then mid (.inr (.inr (.inl ⟨i,h⟩))) else beginAt d exit dst fixed

def chain (i : ℕ) : Addr K N t S :=
  if i = 0 then beginAt d exit dst fixed else slot d exit dst fixed (i-1)

def control : Aux K N t S → Cmd (Addr K N t S)
  | .inl q => .getB (fun o => if o.getD false then mid (.inl (advance d q))
      else finish d exit dst (advance d q).2)
  | .inr (.inl (false,s)) => .getA (fun _ => mid (.inr (.inl (true,s))))
  | .inr (.inl (true,s)) => .putB false (send d exit s)
  | .inr (.inr (.inl i)) => .putB (decide (i.val < t)) (chain d exit dst fixed i.val)
  | .inr (.inr (.inr s)) => next s

def code : Addr K N t S → Cmd (Addr K N t S) :=
  LucasTrie.code d (start d exit dst fixed) dst (port exit) (control d exit dst fixed next)

def entry : Addr K N t S := if fixed then beginAt d exit dst fixed else slot d exit dst fixed t

private theorem ticks (q : Reg K N) (i : ℕ)
    (r : Runs (code d exit dst fixed next) (finish d exit dst (iterate d (i+1) q).2) u a b tree) :
    Runs (code d exit dst fixed next) (mid (.inl q)) u a (tape i b) (timed (i+1) tree) := by
  induction i generalizing q
  all_goals
    rw [timed_succ]
    apply Runs.getB (show code d exit dst fixed next (mid (.inl q)) =
      .getB (fun o => if o.getD false then mid (.inl (advance d q))
        else finish d exit dst (advance d q).2) by rfl)
  case zero => exact r
  case succ i ih => simpa [tape,List.replicate_succ] using ih (advance d q) r

def width (K N : ℕ) (dst : Bool) := span K N + if dst then 2 else 0

def finalRun (s : Seed K N) (u a b : Bits) (tree : Tree) :=
  Runs (code d exit dst fixed next) (jump (exit (sign d s))) u
    (if dst then a else frame d s ++ false::a)
    (if dst then frame d s ++ false::b else b) tree

theorem deliver (s : Seed K N)
    (r : finalRun d exit dst fixed next s u a b tree) :
    Runs (code d exit dst fixed next) (finish d exit dst s) u (false::a) b
      (timed (width K N dst) tree) := by
  cases dst
  · exact LucasTrie.write d (start d exit false fixed) false (port exit)
      (control d exit false fixed next) s (sign d s) r
  · rw [width,ite_eq_left rfl,timed_succ,timed_succ]
    apply Runs.getA (show code d exit true fixed next (mid (.inr (.inl (false,s)))) =
      .getA (fun _ => mid (.inr (.inl (true,s)))) by rfl)
    apply Runs.putB (show code d exit true fixed next (mid (.inr (.inl (true,s)))) =
      .putB false (send d exit s) by rfl)
    exact LucasTrie.write d (start d exit true fixed) true (port exit)
      (control d exit true fixed next) s (sign d s) r

/-- 由调用者提供控制带时，长度 i+1 可与内置装带器的容量无关。 -/
theorem onTape (s : Seed K N) (i : ℕ)
    (r : let y := (iterate d (i+1) (false,s)).2
         finalRun d exit dst false next y u a b tree) :
    Runs (code d exit dst false next) (beginAt d exit dst false) u (frame d s ++ false::a) (tape i b)
      (timed (span K N + (i+1 + width K N dst)) tree) := by
  rw [timed_add,timed_add]
  apply LucasTrie.read
  exact ticks d exit dst false next (false,s) i (deliver d exit dst false next _ r)

def fee (K N t : ℕ) (dst fixed : Bool) := span K N + width K N dst + if fixed then 0 else 2*(t+1)

theorem execute (s : Seed K N)
    (r : let y := (iterate d (t+1) (false,s)).2
         finalRun d exit dst fixed next y u a b tree) :
    Runs (code d exit dst fixed next) (entry d exit dst fixed) u (frame d s ++ false::a) b
      (timed (fee K N t dst fixed) tree) := by
  cases fixed
  · rw [show fee K N t dst false = t+1+(span K N + (t+1 + width K N dst)) by simp [fee];omega,timed_add]
    apply LucasMove.loadTape _ (chain d exit dst false) t
    · rw [entry,ite_eq_right (by decide : ¬ false = true),slot,dite_eq_left (by omega : t < t+1)]
      change Cmd.putB (decide (t < t)) _ = _
      simp
    · intro i hi
      rw [chain,ite_eq_right (by omega : i+1 ≠ 0),Nat.add_sub_cancel,slot,dite_eq_left (by omega : i < t+1)]
      change Cmd.putB (decide (i < t)) _ = _
      simp [hi]
    · exact onTape d exit dst next s t r
  · rw [show fee K N t dst true = span K N + width K N dst by simp [fee],timed_add]
    apply LucasTrie.read
    exact deliver d exit dst true next _ r

theorem run (e : Full K) (hk : 5 ≤ K) (ho : Odd n) (hr : 4*n ≤ (2^K)^N)
    (hu : (2^K)^N ≤ 4*2^K*n) (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : let j := used n v t
         ∀ z, z < 2*n → z ≡ (2^K)^N*v^(2^j) [MOD n] →
         Runs (code d exit dst fixed next) (jump (exit (flags n (v^(2^j)))))
           u (if dst then a else stack (ready d N z n) a) (if dst then stack (ready d N z n) b else b) tree) :
    Runs (code d exit dst fixed next) (entry d exit dst fixed) u (stack (ready d N x n) a) b
      (timed (fee K N t dst fixed) tree) := by
  have hn : n < (2^K)^N := by omega
  rw [stack,← LucasTrie.frameSeed d (show x < (2^K)^N by omega) hn]
  apply execute
  obtain ⟨z,hz,he,eq⟩ := result d e hk ho hr hu hx hv t
  dsimp only [finalRun]
  rw [eq,signSeed d e hk ho hr hu hz he,LucasTrie.frameSeed d (by omega) hn]
  exact r z hz he

end
end BitRace.EF.Criterion.LucasResident
