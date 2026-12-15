import RacePortBranch
import BitRace.Replay.FrameReader

/-! 对外入口只有一个选择位。逐位读 n，过长分支在第一个越界位直接拒绝。
    读完时才计算根和是否分流。实际指令表只依赖有限前缀、配方与选择位。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}

namespace Entry
abbrev Pick := ℕ → Bool → ℕ
abbrev Ctrl (K N : ℕ) := Option (Bool × Buffer (K*N)) ⊕ Unit ⊕ One K N

def enter (s : One K N) : Ctrl K N := .inr (.inr s)
def stop (K N : ℕ) : Ctrl K N := .inr (.inl ())
def scan (bit : Bool) (l : Buffer (K*N)) : Ctrl K N := .inl (some (bit,l))
def init (K N : ℕ) : Ctrl K N := .inl none

def rootAt (K N : ℕ) (A : Pick) (n : ℕ) (bit : Bool) := A n bit % (2^K)^N
def cert (K N : ℕ) (W : Recipe) (A : Pick) (n : ℕ) (bit : Bool) :=
  bind W (rootAt K N A n bit) n

noncomputable section
variable (d : Codec K) (N : ℕ) (W : Recipe) (A : Pick)

def route (bit : Bool) (n : ℕ) : Ctrl K N :=
  if gate K N (cert K N W A n bit) n then
    enter (beginWrite (root d N W) (Stream.initial K none) (seed K N (rootAt K N A n bit) n))
  else stop K N

def step (bit : Bool) (l : Buffer (K*N)) : Option Bool → Ctrl K N
  | none => route d N W A bit (BitRace.Frame.val l.val)
  | some v => if h : l.val.length<K*N then scan bit ⟨l.val++[v],by simp;omega⟩ else stop K N

def code : Ctrl K N → Cmd (Ctrl K N)
  | .inl none => .toss fun bit => scan bit ⟨[],by simp⟩
  | .inl (some (bit,l)) => .read (step d N W A bit l)
  | .inr (.inl _) => .halt false
  | .inr (.inr s) => match program d N W s with
    | .halt ok => .halt ok
    | .read j => .read (enter ∘ j)
    | .toss j => .toss (enter ∘ j)
    | .getA j => .getA (enter ∘ j)
    | .getB j => .getB (enter ∘ j)
    | .putA v q => .putA v (enter q)
    | .putB v q => .putB v (enter q)

theorem embedded {s : One K N} (h : Runs (program d N W) s u a b tree) :
    Runs (code d N W A) (enter s) u a b tree := by
  induction h with
  | halt eq => exact .halt (by rw [enter,code,eq])
  | read eq _ ih => exact .read (j:=enter ∘ _) (by rw [enter,code,eq]) ih
  | toss eq _ _ ih ij => exact .toss (j:=enter ∘ _) (by rw [enter,code,eq]) ih ij
  | getA eq _ ih => exact .getA (j:=enter ∘ _) (by rw [enter,code,eq]) ih
  | getB eq _ ih => exact .getB (j:=enter ∘ _) (by rw [enter,code,eq]) ih
  | putA eq _ ih => exact .putA (by rw [enter,code,eq]) ih
  | putB eq _ ih => exact .putB (by rw [enter,code,eq]) ih

def payload (K N : ℕ) := fee K N+Stream.time K N

theorem routed (bit : Bool) (hn : n<(2^K)^N) :
    Runs (code d N W A) (route d N W A bit n) [] [] []
      (timed (if gate K N (cert K N W A n bit) n then payload K N else 0)
        (.halt (answer K N (cert K N W A n bit) n))) := by
  rw [route,answer]
  cases g : gate K N (cert K N W A n bit) n with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,Bool.false_and,timed]
    exact .halt rfl
  | true =>
    obtain ⟨hN,hr,p,x,y,e,v⟩ := pass g
    obtain ⟨two,ho,_,_,_⟩ := tracePair p v
    have hv (z : ℕ) : convert ((2^K)^N) n z<2*n := by
      have h := shiftLt (by omega : 0<n) ((2^K)^N) (((2^K)^N*z)%n)
      unfold convert;omega
    rw [ite_eq_left rfl,ite_eq_left rfl,Bool.true_and,payload,timed_add]
    apply embedded
    apply direct d W _ _ (X:=rootAt K N A n bit) (Nat.mod_lt _ (by positivity)) hn g e
    rw [←corrected p v (Nat.mod_modEq ((2^K)^N*x) n) (Nat.mod_modEq ((2^K)^N*y) n)]
    exact Stream.halt d _ _ _ (s:=none) ⟨rfl,rfl⟩ hN ho hr (hv x) (hv y)
end
end Entry
end BitRace.OrbitEnd.Feed.Port
