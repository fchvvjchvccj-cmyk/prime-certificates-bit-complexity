import BitRace.Replay.Composite.Affine
import BitRace.Replay.Composite.Digits

/-! 每次处理 B² 进制的一位。根每轮增长一个 B 进制位。
    全部控制类型只依赖固定的 B，与栈帧长度无关。 -/
namespace BitRace.Replay.Composite.Radix

open BitRace.Replay.Composite.Affine

inductive Reg where
  | f | u | s | p | src | mark | a | r
  deriving DecidableEq

instance : Fintype Reg :=
  ⟨{.f,.u,.s,.p,.src,.mark,.a,.r},by intro t; cases t <;> simp⟩

inductive Mode where
  | div | mul | root
  deriving DecidableEq

instance : Fintype Mode :=
  ⟨{.div,.mul,.root},by intro t; cases t <;> simp⟩

abbrev D (B : ℕ) := Fin (B^2)

inductive Phase (B : ℕ) where
  | init
  | read (m : Mode)
  | pick (m : Mode) (d : D B) (last : Bool)
  | save (m : Mode) (d i : D B) (last : Bool)
  | endOf (m : Mode)
  | clear (hit : Bool)
  deriving Fintype

variable {B : ℕ} [NeZero B]

def digit (B : ℕ) [NeZero B] (x : ℕ) : D B :=
  ⟨x % B^2, Nat.mod_lt _ (pow_pos (NeZero.pos B) _)⟩

def frame (f u s p z t a r : ℕ) : Vec Reg
  | .f => f
  | .u => u
  | .s => s
  | .p => p
  | .src => z
  | .mark => t
  | .a => a
  | .r => r

/-- 只在候选进位非负时允许取该位。 -/
def diff (B : ℕ) (m : Mode) (d i : ℤ) (x : Vec Reg) : ℤ :=
  match m with
  | .div => (B:ℤ)^2*x .r + d - i*x .f
  | .mul => 0
  | .root => (B:ℤ)^2*x .r + d - i*(2*B*x .a+i)

def raw (q : Phase B) (x : Vec Reg) : Vec (Reg ⊕ D B) := fun j =>
  match j with
  | .inr i => match q with
    | .pick m d _ => diff B m d.val i.val x
    | .endOf .mul => x .p - 1
    | .endOf .root => -x .r
    | _ => 0
  | .inl t => match q with
    | .init => match t with
      | .f | .u => x t
      | .src => x .u - 1
      | .mark => 1
      | _ => 0
    | .read _ => match t with
      | .src | .mark => (B:ℤ)^2*x t
      | _ => x t
    | .pick .. => x t
    | .save m d i _ => match t with
      | .a => match m with
        | .div => (B:ℤ)^2*x .a + i.val
        | .mul => (B:ℤ)^2*x .a + (d.val:ℤ)*x .s
        | .root => (B:ℤ)*x .a + i.val
      | .r => diff B m d.val i.val x
      | _ => x t
    | .endOf .div => match t with
      | .f | .u => x t
      | .s | .src => x .r + 1
      | .p => x .a
      | .mark => 1
      | _ => 0
    | .endOf .mul => match t with
      | .f | .u | .s | .p => x t
      | .src => x .a - 4*x .p
      | .mark => 1
      | _ => 0
    | .endOf .root | .clear _ => match t with
      | .f | .u => x t
      | _ => 0

def chooseDigit (m : Mode) (h : Vec (Reg ⊕ D B)) : D B :=
  let lim := match m with
    | .div => B^2-1
    | .root => B-1
    | .mul => 0
  digit B (Nat.findGreatest (fun i => 0 ≤ h (.inr (digit B i))) lim)

def jump (q : Phase B) (h : Vec (Reg ⊕ D B)) : Option (Phase B) :=
  match q with
  | .init => some (.read .div)
  | .read m => some (.pick m (digit B (h (.inl .src)).toNat) (decide (h (.inl .mark) ≠ 0)))
  | .pick m d l => some (.save m d (chooseDigit m h) l)
  | .save m _ _ l => some (if l then .endOf m else .read m)
  | .endOf .div => some (.read .mul)
  | .endOf .mul =>
    if 0 ≤ h (.inl .src) ∧ 0 ≤ h (.inr (digit B 0)) then some (.read .root)
    else some (.clear false)
  | .endOf .root => some (.clear (decide (0 ≤ h (.inr (digit B 0)))))
  | .clear _ => none

def program (B : ℕ) [NeZero B] : Op Reg (D B) (Phase B) where
  lin q x i := raw q x i - raw q 0 i
  bias q := raw q 0
  next := jump
  split := by
    intro q x y i
    cases i <;> cases q <;> simp only [raw,diff,Pi.zero_apply]
    all_goals
      repeat' split
      all_goals ring

theorem val (q : Phase B) (x : Vec Reg) (i : Reg ⊕ D B) :
    value (program B) q x i = raw q x i := by simp [value,program]

variable {n f u s p z t a r : ℕ}

theorem fits (hf : f < 2^n) (hu : u < 2^n) (hs : s < 2^n) (hp : p < 2^n)
    (hz : z < 2^n) (ht : t < 2^n) (ha : a < 2^n) (hr : r < 2^n) :
    Fits n (frame f u s p z t a r) := by
  intro i
  cases i <;> simp [frame] <;> norm_cast

theorem same {v : Vec Reg} (hv : Fits n v) (i : Reg) : v i % 2^n = v i :=
  Int.emod_eq_of_lt (hv i).1 (hv i).2

theorem pos_iff (x : ℤ) (n : ℕ) : 0 ≤ x / 2^n ↔ 0 ≤ x := by
  constructor
  · intro h
    have hl := Int.emod_nonneg x (show (2:ℤ)^n ≠ 0 by positivity)
    have := Int.ediv_mul_add_emod x (2^n)
    nlinarith [mul_nonneg h (show (0:ℤ) ≤ 2^n by positivity)]
  · intro h
    exact Int.ediv_nonneg h (by positivity)

theorem mod_of_eq {x : ℤ} {y : ℕ} (he : x = y) (hy : y < 2^n) :
    x % 2^n = (y : ℤ) := by
  rw [he]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hy)

end BitRace.Replay.Composite.Radix
