import Mathlib

namespace UniformPair

def Target : Prop := by
  classical
  exact
    let Bits := List Bool
    let Code := fun k : ℕ => Fin (k+1) → Fin 8 × Bool × (Option Bool → Fin (k+1))
    let run := fun (k : ℕ) (P : Code k) (coins : Bool) (n : ℕ) (w : Bits) (t : ℕ) =>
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
    let budget := fun b : ℕ => 8 * (3 + b * (6 * (b + 2) + 20))
    ∃ (k h C d : ℕ) (gen : Code k) (ver : Code h), 0 < C ∧
      ∀ n : ℕ,
        let T := C*(n.size+1)^d
        (∃ c : Bits, run k gen true n [] T = some (decide n.Prime,c) ∧
          (n.Prime → 0 < c.length ∧ c.length ≤ budget n.size ∧
            ∃ o, run h ver false n c T = some (true,o))) ∧
        (∀ c : Bits, ∃ a o, run h ver false n c T = some (a,o) ∧
          (a = true → n.Prime ∧ 0 < c.length ∧ c.length ≤ budget n.size))

abbrev Bits := List Bool
abbrev Code (k : ℕ) := Fin (k+1) → Fin 8 × Bool × (Option Bool → Fin (k+1))

def loop {k : ℕ} (P : Code k) (coins : Bool) (t : ℕ) :=
  Nat.rec (motive := fun _ => Fin (k+1) → Bits → Bits → Bits → Bits → Bits →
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

def run (k : ℕ) (P : Code k) (coins : Bool) (n : ℕ) (w : Bits) (t : ℕ) :=
  loop P coins t 0 n.bits w [] [] []

def budget (b : ℕ) := 8 * (3 + b * (6 * (b + 2) + 20))

theorem loop_step {k : ℕ} (P : Code k) (coins : Bool) (t : ℕ) (pc : Fin (k+1))
    (x y a b o : Bits) : loop P coins (t+1) pc x y a b o =
    let ins := P pc
    let bit := ins.2.1
    let jump := ins.2.2
    let go := loop P coins t (jump none)
    match ins.1.val with
    | 0 => if coins && !y.isEmpty then none else some (bit,o.reverse)
    | 1 => loop P coins t (jump x.head?) x.tail y a b o
    | 2 => if coins && y.isEmpty then none else loop P coins t (jump y.head?) x y.tail a b o
    | 3 => go x y (bit::a) b o
    | 4 => loop P coins t (jump a.head?) x y a.tail b o
    | 5 => go x y a (bit::b) o
    | 6 => loop P coins t (jump b.head?) x y a b.tail o
    | _ => go x y a b (bit::o) := by rfl

/-- 只保留判定需要的指令。空操作可由同一个栈上的压入和弹出实现。 -/
inductive Cmd (σ : Type) where
  | stop (v : Bool)
  | read (j : Option Bool → σ)
  | putA (v : Bool) (q : σ)
  | getA (j : Option Bool → σ)
  | putB (v : Bool) (q : σ)
  | getB (j : Option Bool → σ)
  | skip (q : σ)

variable {σ : Type}

def eval (P : σ → Cmd σ) : ℕ → σ → Bits → Bits → Bits → Option Bool
  | 0, _, _, _, _ => none
  | t+1, q, x, a, b =>
    match P q with
    | .stop v => some v
    | .read j => eval P t (j x.head?) x.tail a b
    | .putA v s => eval P t s x (v::a) b
    | .getA j => eval P t (j a.head?) x a.tail b
    | .putB v s => eval P t s x a (v::b)
    | .getB j => eval P t (j b.head?) x a b.tail
    | .skip s => eval P t s x a b

def Decides (f : ℕ → Bool) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (P : σ → Cmd σ) (q : σ) (C d : ℕ), 0 < C ∧
    ∀ n : ℕ, eval P (C * (n.size+1)^d) q n.bits [] [] = some (f n)

def primeFlag (n : ℕ) := decide n.Prime

/-- 空随机带上，成功运行不会尝试读取随机位，写出操作不改变判定位。 -/
def eraseOutput {k : ℕ} (P : Code k) (pc : Fin (k+1)) : Cmd (Fin (k+1)) :=
  let ins := P pc
  let j := ins.2.2
  match ins.1.val with
  | 0 => .stop ins.2.1
  | 1 => .read j
  | 2 => .stop false
  | 3 => .putA ins.2.1 (j none)
  | 4 => .getA j
  | 5 => .putB ins.2.1 (j none)
  | 6 => .getB j
  | _ => .skip (j none)

theorem erase_ok {k : ℕ} (P : Code k) (t : ℕ) (pc : Fin (k+1)) (x a b o : Bits)
    (v : Bool) (w : Bits) (h : loop P true t pc x [] a b o = some (v,w)) :
    eval (eraseOutput P) t pc x a b = some v := by
  induction t generalizing pc x a b o with
  | zero => contradiction
  | succ t ih =>
    obtain ⟨op,bit,j,he⟩ : ∃ op bit j, P pc = (op,bit,j) :=
      ⟨_,_,_,rfl⟩
    rw [eval, eraseOutput, he]
    rw [loop_step, he] at h
    fin_cases op
    · exact congrArg some (Prod.mk.inj (Option.some.inj h)).1
    · exact ih _ _ _ _ _ h
    · contradiction
    all_goals exact ih _ _ _ _ _ h

theorem necessary : Target → Decides primeFlag := by
  intro h
  obtain ⟨k, _, C, d, P, _, hc, hall⟩ := h
  refine ⟨Fin (k+1), inferInstance, eraseOutput P, 0, C, d, hc, ?_⟩
  intro n
  obtain ⟨w, hw, _⟩ := (hall n).1
  exact erase_ok P _ 0 n.bits [] [] [] (primeFlag n) w hw

end UniformPair
