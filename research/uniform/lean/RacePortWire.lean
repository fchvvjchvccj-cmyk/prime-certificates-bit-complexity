import RacePortShift

/-! 固定列宽和列数。只读完帧后才按完整种子查询写回内容。
    写回时保留种子和倒数位置，不把两份结果同时放进地址。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}

structure Plan (K N : ℕ) where
  ok : Seed K N → Bool
  out : Bool → Seed K N → Bits

abbrev Local (K N : ℕ) := Seed K N × Option (Bool × Fin (span K N+1))
abbrev PC (K N : ℕ) (S : Type) := LucasTrie.Addr K N (Local K N ⊕ S)

def inner (s : Local K N) : PC K N S := .inr (.inr (.inl s))
def outer (s : S) : PC K N S := .inr (.inr (.inr s))
def start (s : Seed K N) : PC K N S := inner (s,none)

def liftCmd (f : S → PC K N S) : Cmd S → Cmd (PC K N S)
  | .halt ok => .halt ok
  | .read j => .read (f ∘ j)
  | .toss j => .toss (f ∘ j)
  | .getA j => .getA (f ∘ j)
  | .getB j => .getB (f ∘ j)
  | .putA v s => .putA v (f s)
  | .putB v s => .putB v (f s)

noncomputable section
variable (d : Codec K) (p : Plan K N) (M : S → Cmd S) (q : S)

def send (s : Seed K N) (side : Bool) (endAt : PC K N S) : ℕ → PC K N S
  | 0 => endAt
  | i+1 => inner (s,some (side,⟨i%(span K N+1),Nat.mod_lt _ (by omega)⟩))

def first (s : Seed K N) := send s false (outer q) (p.out false s).length

def after (s : Seed K N) (side : Bool) : PC K N S :=
  if side then first p q s else outer q

def output : Local K N ⊕ S → Cmd (PC K N S)
  | .inr v => liftCmd outer (M v)
  | .inl (s,none) =>
    if p.ok s then .getA fun _ => send s true (first p q s) (p.out true s).length
    else .halt false
  | .inl (s,some (side,i)) =>
    let v := (p.out side s)[i.val]?.getD false
    let r := send s side (after p q s side) i.val
    if side then .putB v r else .putA v r

def machine : PC K N S → Cmd (PC K N S) :=
  LucasTrie.code d start false (fun _ => .inr q) (output p M q)

def initial (d : Codec K) (N : ℕ) (S : Type) : PC K N S := LucasTrie.load d start []

theorem embed {v : S} (h : Runs M v u a b tree) :
    Runs (machine d p M q) (outer v) u a b tree := by
  induction h with
  | halt eq => exact .halt (by change liftCmd outer (M _) = _;rw [eq];rfl)
  | read eq _ ih => exact .read (j := outer ∘ _) (by change liftCmd outer (M _) = _;rw [eq];rfl) ih
  | toss eq _ _ ih ij => exact .toss (j := outer ∘ _) (by change liftCmd outer (M _) = _;rw [eq];rfl) ih ij
  | getA eq _ ih => exact .getA (j := outer ∘ _) (by change liftCmd outer (M _) = _;rw [eq];rfl) ih
  | getB eq _ ih => exact .getB (j := outer ∘ _) (by change liftCmd outer (M _) = _;rw [eq];rfl) ih
  | putA eq _ ih => exact .putA (by change liftCmd outer (M _) = _;rw [eq];rfl) ih
  | putB eq _ ih => exact .putB (by change liftCmd outer (M _) = _;rw [eq];rfl) ih

end
end BitRace.OrbitEnd.Feed.Port
