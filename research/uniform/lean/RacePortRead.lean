import RacePortEntry

/-! 两条选择路径均先读到输入末尾或首个越界位。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}
namespace Entry
noncomputable section
variable (d : Codec K) (N : ℕ) (W : Recipe) (A : Pick)

theorem short (bit : Bool) (l : Buffer (K*N)) (r : Bits) (eq : l.val++r=n.bits)
    (hn : n.size≤K*N) (rest : Runs (code d N W A) (route d N W A bit n) [] [] [] tree) :
    Runs (code d N W A) (scan bit l) r [] [] (timed (r.length+1) tree) := by
  induction r generalizing l with
  | nil =>
    rw [List.append_nil] at eq
    rw [timed_succ]
    apply Runs.read (j:=step d N W A bit l) rfl
    simpa only [List.head?_nil,step,eq,BitRace.Frame.decode_bits,List.tail_nil,List.length_nil,timed,Function.iterate_zero_apply] using rest
  | cons v r ih =>
    have h := Nat.size_eq_bits_len n
    rw [←eq,List.length_append,List.length_cons] at h
    have lt : l.val.length<K*N := by omega
    rw [List.length_cons,timed_succ]
    apply Runs.read (j:=step d N W A bit l) rfl
    rw [List.head?_cons,step,dite_eq_left lt,List.tail_cons]
    exact ih _ (by simpa using eq)

theorem long (bit : Bool) (l : Buffer (K*N)) (r : Bits) (h : K*N<l.val.length+r.length) :
    Runs (code d N W A) (scan bit l) r [] []
      (timed (K*N-l.val.length+1) (.halt false)) := by
  induction r generalizing l with
  | nil => have := l.property;simp at h;omega
  | cons v r ih =>
    rw [timed_succ]
    apply Runs.read (j:=step d N W A bit l) rfl
    rw [List.head?_cons,step,List.tail_cons]
    by_cases lt : l.val.length<K*N
    · rw [dite_eq_left lt]
      rw [show K*N-l.val.length=K*N-(l.val++[v]).length+1 by simp;omega]
      exact ih _ (by simp at h ⊢;omega)
    · rw [dite_eq_right lt,Nat.sub_eq_zero_of_le (by omega),timed]
      exact .halt rfl

def activeGate (K N : ℕ) (W : Recipe) (A : Pick) (n : ℕ) (bit : Bool) :=
  decide (n.size≤K*N) && gate K N (cert K N W A n bit) n

def ok (K N : ℕ) (W : Recipe) (A : Pick) (n : ℕ) (bit : Bool) :=
  activeGate K N W A n bit && (cert K N W A n bit).run n

def delay (K N : ℕ) (W : Recipe) (A : Pick) (n : ℕ) (bit : Bool) :=
  min n.size (K*N)+1+(if activeGate K N W A n bit then payload K N else 0)

def child (K N : ℕ) (W : Recipe) (A : Pick) (n : ℕ) (bit : Bool) :=
  timed (delay K N W A n bit) (.halt (ok K N W A n bit))

def treeAt (K N : ℕ) (W : Recipe) (A : Pick) (n : ℕ) :=
  Replay.Tree.fork (child K N W A n false) (child K N W A n true)

theorem branch (n : ℕ) (bit : Bool) :
    Runs (code d N W A) (scan bit ⟨[],by simp⟩) n.bits [] [] (child K N W A n bit) := by
  by_cases h : n.size≤K*N
  · have hn : n<(2^K)^N := by rw [←pow_mul];exact Nat.size_le.mp h
    have r := short d N W A bit ⟨[],by simp⟩ n.bits rfl h (routed d N W A bit hn)
    simp only [child,delay,ok,activeGate,decide_eq_true h,Bool.true_and,min_eq_left h,timed_add]
    rw [Nat.size_eq_bits_len,answer] at r
    exact r
  · simpa [child,delay,ok,activeGate,h,min_eq_right (by omega : K*N≤n.size)] using
      long d N W A bit ⟨[],by simp⟩ n.bits (by simp [Nat.size_eq_bits_len];omega)

theorem execute (n : ℕ) :
    Runs (code d N W A) (init K N) n.bits [] [] (treeAt K N W A n) :=
  .toss rfl (branch d N W A n false) (branch d N W A n true)
end
end Entry
end BitRace.OrbitEnd.Feed.Port
