import BitRace.Replay.StretchMachine

/-! The generator does not get either a vector of coefficients or an input length
as advice. Fix a codec and a finite transducer, take exactly the original low-order
digits in their actual order, and interpret the emitted digits as two vectors. -/
namespace BitRace.PowerClass.Stretch

abbrev Block (K : ℕ) := Fin (2^K)
abbrev Layer (I : Type) (K : ℕ) := I → Block K
abbrev Vec (I : Type) := I → ℕ

/-- A transition sees exactly one modulus block and one raw-word block.
Neither an arithmetic oracle nor a position depending on the length is provided. -/
abbrev Feeder (Q I : Type) (K : ℕ) :=
  Q → Block K → Block K → Q × Layer I K × Layer I K

variable {Q I : Type} {K u m : ℕ}

def low (K n : ℕ) : Block K := ⟨n % 2^K, Nat.mod_lt _ (by positivity)⟩

def joinBlock (a : Layer I K) (f : Vec I) : Vec I := fun i => (a i).val + 2^K * f i

def down (K : ℕ) (f : Vec I) : Vec I := fun i => f i / 2^K

theorem low_join (a : Layer I K) (f : Vec I) (i : I) :
    low K (joinBlock a f i) = a i := by
  apply Fin.ext
  exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (a i).isLt)

theorem down_join (a : Layer I K) (f : Vec I) : down K (joinBlock a f) = f := by
  funext i
  rw [down,joinBlock,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (a i).isLt,
    Nat.zero_add]

theorem down_zero (K : ℕ) : down K (fun _ : I => 0) = fun _ => 0 := by
  funext i
  exact Nat.zero_div _

theorem join_bound (a : Layer I K) (f : Vec I) (i : I) (J : ℕ)
    (hf : f i < (2^K)^J) : joinBlock a f i < (2^K)^(J+1) := by
  have ht := Nat.mul_le_mul_left (2^K) (show f i + 1 ≤ (2^K)^J from hf)
  rw [Nat.mul_succ] at ht
  rw [joinBlock,pow_succ',Nat.add_comm]
  exact lt_of_lt_of_le (Nat.add_lt_add_left (a i).isLt _) ht

def build (F : Feeder Q I K) : Q → ℕ → ℕ → ℕ → Q × Vec I × Vec I
  | q, 0, _, _ => (q, fun _ => 0, fun _ => 0)
  | q, J+1, n, x =>
    let c := F q (low K n) (low K x)
    let t := build F c.1 J (n/2^K) (x/2^K)
    (t.1, joinBlock c.2.1 t.2.1, joinBlock c.2.2 t.2.2)

theorem build_bound (F : Feeder Q I K) (q : Q) (J n x : ℕ) (i : I) :
    (build F q J n x).2.1 i < (2^K)^J ∧ (build F q J n x).2.2 i < (2^K)^J := by
  induction J generalizing n x q with
  | zero => simp only [build,pow_zero,Nat.zero_lt_one,and_self]
  | succ J ih =>
    let c := F q (low K n) (low K x)
    obtain ⟨l,r⟩ := ih c.1 (n/2^K) (x/2^K)
    simp only [build]
    exact ⟨join_bound _ _ _ _ l,join_bound _ _ _ _ r⟩

/-- The symbols and the scanner are independent of the proofs of the lists'
format below. Only fixed-width symbols are consumed or emitted. -/
structure Codec (I : Type) (K u m : ℕ) where
  read : Column u → Block K × Block K
  write : Layer I K → Layer I K → Block K → Bool → Bool → Column m

def blank (C : Codec I K u m) (flag : Bool) : Column m :=
  C.write (fun _ => low K 0) (fun _ => low K 0) (low K 0) false flag

def feederMap (C : Codec I K u m) (F : Feeder Q I K) : Map (Bool × Q) u m where
  zero := blank C false
  mark := blank C true
  step := fun s z =>
    let d := C.read z
    let c := F s.2 d.1 d.2
    ((false,c.1),C.write c.2.1 c.2.2 d.1 s.1 false)

/-- A column list has been decoded in lockstep, including the last row. -/
inductive Source (C : Codec I K u m) : ℕ → ℕ → ℕ → List (Column u) → Prop where
  | nil (n x : ℕ) : Source C 0 n x []
  | cons {n x J : ℕ} {z : Column u} {zs : List (Column u)}
      (head : C.read z = (low K n,low K x))
      (tail : Source C J (n/2^K) (x/2^K) zs) :
      Source C (J+1) n x (z :: zs)

theorem Source.length {C : Codec I K u m} {J n x : ℕ} {cs : List (Column u)}
    (s : Source C J n x cs) : cs.length = J := by
  induction s with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- The output stream specification; arithmetic columns and the two one-hot
markers are checked together, so no marker displacement can go uncharged. -/
def output (C : Codec I K u m) :
    ℕ → Vec I → Vec I → ℕ → ℕ → ℕ → List (Column m)
  | 0, _, _, _, _, _ => []
  | J+1, f, g, n, a, b =>
    C.write (fun i => low K (f i)) (fun i => low K (g i))
      (low K n) (decide (a%2=1)) (decide (b%2=1)) ::
    output C J (down K f) (down K g) (n/2^K) (a/2) (b/2)

end BitRace.PowerClass.Stretch
