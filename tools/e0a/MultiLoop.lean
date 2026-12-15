import RaceFeedPort

/-! 从两栈的独立三轨帧开始。每轮把 A 上的累积量乘以下一帧，读取一位续接标志。 -/
namespace BitRace.OrbitEnd.Multi
open EF.Criterion Replay Sweep Feed LucasSweep

abbrev Control (K : ℕ) := Stream.Port K (Bool ⊕ Bool)
def start (K : ℕ) : Control K := .inl (Stream.initial K none)
def more (K : ℕ) (v : Bool) : Option Bool → Control K
  | some true => start K
  | some false => .inr (.inr v)
  | none => .inr (.inr false)

def next (K : ℕ) : Bool ⊕ Bool → Cmd (Control K)
  | .inl v => .getB (more K v)
  | .inr v => .halt v

variable {K N n x y z : ℕ} (d : Codec K)
def machine : Control K → Cmd (Control K) := Stream.port d Sum.inl (next K)

def tape (N n : ℕ) (b : Bits) : List ℕ → Bits
  | [] => false::b
  | x::xs => true::stack (ready d N x n) (tape N n b xs)

def passes (K N m : ℕ) := m*(Stream.time K N+1)
def hit (n : ℕ) (xs : List ℕ) := decide ((xs.prod:ZMod n)≠0)

theorem finite (K : ℕ) :
    ∃ k, ∃ j : Replay.Addr (Control K) ≃ Fin (k+1), j (active (start K))=0 :=
  Replay.addresses _

theorem red (ho : Odd n) (eq : (2^K)^N*z ≡ x*y [MOD n]) (r : ℕ) :
    ((z:ZMod n)*r≠0) ↔ (x:ZMod n)*y*r≠0 := by
  have unit := (ZMod.isUnit_iff_coprime ((2^K)^N) n).mpr
    (((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N)
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul] at eq
  rw [←eq,mul_assoc]
  exact not_congr ⟨fun h => by rw [h,mul_zero],fun h => unit.mul_left_cancel (by rw [h,mul_zero])⟩

theorem run (u a b : Bits) (hn : 0<N) (ho : Odd n) (room : 4*n≤(2^K)^N)
    (xs : List ℕ) (hx : x<2*n) (hy : y<2*n) (ok : ∀ v ∈ xs, v<2*n) :
    Runs (machine d) (start K) u (stack (ready d N x n) a)
      (stack (ready d N y n) (tape d N n b xs))
      (timed (passes K N (xs.length+1)) (.halt (hit n (x::y::xs)))) := by
  induction xs generalizing x y with
  | nil =>
    rw [show passes K N ([].length (α:=ℕ)+1)=Stream.time K N+1 by simp [passes],
      timed_add,timed_succ]
    apply Stream.onward d Sum.inl (next K) (X:=x) (Y:=y) (s:=none)
      ⟨rfl,rfl⟩ hn ho room hx hy
    intro z _ _
    rw [show hit n [x,y] = Inline.Narrow.hit n x y by simp [hit,Inline.Narrow.hit]]
    exact .getB (j:=more K _) rfl (.halt rfl)
  | cons v vs ih =>
    have cost : passes K N ((v::vs).length+1) =
        Stream.time K N + (passes K N (vs.length+1)+1) := by
      rw [List.length_cons,passes,passes,Nat.succ_mul];omega
    rw [cost,timed_add,timed_succ]
    apply Stream.onward d Sum.inl (next K) (X:=x) (Y:=y) (s:=none)
      ⟨rfl,rfl⟩ hn ho room hx hy
    intro z hz eq
    have e : hit n (z::v::vs) = hit n (x::y::v::vs) := by
      apply Bool.eq_iff_iff.mpr
      simp only [hit,decide_eq_true_eq,List.prod_cons,Nat.cast_mul]
      simpa only [List.prod_cons,Nat.cast_mul,mul_assoc] using red ho eq (v::vs).prod
    rw [←e]
    exact .getB (j:=more K _) rfl (ih hz (ok _ List.mem_cons_self)
      (fun w m => ok w (List.mem_cons_of_mem _ m)))

end BitRace.OrbitEnd.Multi
