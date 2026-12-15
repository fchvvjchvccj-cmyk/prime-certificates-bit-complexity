module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Shared model for L-prime-certificates-faster-uniform-bit-race.
The local definitions from the task are given names so that the proofs can share them. -/

@[expose] public section

namespace BitRace

abbrev Bits := List Bool
abbrev Code (k : ℕ) := Fin (k + 1) → Fin 8 × Bool × (Option Bool → Fin (k + 1))

def run (k : ℕ) (P : Code k) (coins : Bool) (n : ℕ) (w : Bits) (t : ℕ) :=
  let loop := Nat.rec (motive := fun _ => Fin (k+1) → Bits → Bits → Bits → Bits → Bits →
      Option (Bool × Bits))
    (fun _ _ _ _ _ _ => none)
    (fun _ recStep pc x y a b o =>
      let ins := P pc
      let bit := ins.2.1
      let jump := ins.2.2
      let go := recStep (jump none)
      match ins.1.val with
      | 0 => if coins && !y.isEmpty then none else some (bit,o.reverse)
      | 1 => recStep (jump x.head?) x.tail y a b o
      | 2 => if coins && y.isEmpty then none else recStep (jump y.head?) x y.tail a b o
      | 3 => go x y (bit::a) b o
      | 4 => recStep (jump a.head?) x y a.tail b o
      | 5 => go x y a (bit::b) o
      | 6 => recStep (jump b.head?) x y a b.tail o
      | _ => go x y a b (bit::o)) t
  loop 0 n.bits w [] [] []

def edges (b : ℕ) (xs : List ℕ) := (b :: xs).zip xs

def path (b : ℕ) (xs : List ℕ) : Prop :=
  ((b :: xs).getLast?.getD b) ≤ 64 ∧
  ∀ e ∈ edges b xs, 64 < e.1 ∧ e.1 / 2 + 2 ≤ e.2 ∧ e.2 < e.1

def bill (b : ℕ) (xs : List ℕ) (k : ℕ) :=
  ((edges b xs).map (fun e => e.1 * (e.2 - 1 + k))).sum

def budget (b : ℕ) := 8 * (3 + b * (6 * (b + 2) + 20))

noncomputable def miller (p : ℕ) :=
  let d := (p-1) / 2^((p-1).factorization 2)
  let cap := min (p-2) ⌊2 * (Real.log p)^2⌋₊
  (cap-1) * (d.size-1) * p.size

def weight (z : Bits) := (1 : ℚ) / 2^z.length

/-- D, E and F must refer to a single fixed pair, including the same timing functions. -/
structure Machines where
  k : ℕ
  h : ℕ
  gen : Code k
  ver : Code h
  Z : ℕ → Finset Bits
  out : ℕ → Bits → Bool × Bits
  g : ℕ → Bits → ℕ
  ans : ℕ → Bits → Bool × Bits
  v : ℕ → Bits → ℕ

def Machines.ok (M : Machines) (n : ℕ) :=
  (M.Z n).filter (fun z => (M.out n z).1 = true)

def Machines.G (M : Machines) (n : ℕ) :=
  ((M.Z n).sum (fun z => weight z * (M.g n z : ℚ))) / ((M.ok n).sum weight)

end BitRace
