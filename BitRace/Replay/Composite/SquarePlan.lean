import BitRace.Replay.Composite.SquareLoad

/-! 固定筛、仿射平方、二幂判别式和后端在同一张双栈控制表上的执行。 -/
namespace BitRace.Replay.Composite.SquareTest

open Radix Radix.Pre BitRace.Replay.Composite.Dyadic Columns
noncomputable section

variable {A V : Type} {K n : ℕ} {xs : List Test} {W : Screen.Filter A}

structure Tail (K : ℕ) (xs : List Test) (W : Screen.Filter A) (V : Type) where
  fits : FitsList K xs
  L : V → Cmd V
  q : V
  tree : ℕ → Tree
  runs : ∀ n : ℕ, n%2 = 1 → blocked W n = false → caught xs n = false → hit n = false →
    Runs L q [] (packet (H K n.size) n (factor n) ((n-1)/factor n)) [] (tree n)

def spent (K : ℕ) (xs : List Test) (n : ℕ) :=
  tried n xs * cost (rounds K n.size) (H K n.size)
def division (K n : ℕ) :=
  passes (rounds K n.size) n (factor n)*(36*H K n.size+2)
def stop (W : Screen.Filter A) (xs : List Test) (n : ℕ) :=
  blocked W n || caught xs n || hit n
def front (K : ℕ) (W : Screen.Filter A) (xs : List Test) (n : ℕ) :=
  setup K n + (if blocked W n then 0 else
    spent K xs n + if caught xs n then 0 else division K n)

theorem prime (W : Screen.Filter A) (xs : List Test) (hp : n.Prime) (ho : n%2 = 1) :
    stop W xs n = false := by
  obtain ⟨h₁,h₂⟩ := Dyadic.safe hp ho W
  simp [stop,h₁,h₂,safe hp]

variable [NeZero K] [Fintype V] (B : Tail K xs W V)

def after : Device where
  S := StatePC (base K) V
  L := Pre.table (base K) B.L B.q
  q := Affine.entry (machine (base K)) V (true,.init)

def device := chain (base K) (after B) xs

abbrev PC := Loader.PC (Q K × A) (device B).S (w K + w K)

def endTree (n : ℕ) := pad (division K n) (if hit n then .halt false else B.tree n)
def inside (n : ℕ) := pad (spent K xs n) (if caught xs n then .halt false else endTree B n)

theorem start (ho : n%2 = 1) (hw : blocked W n = false) :
    Runs (device B).L (device B).q [] (packet (H K n.size) n (factor n) 0) [] (inside B n) := by
  have hn : 1 < n := by simp [blocked] at hw; omega
  obtain ⟨hf,hl,_⟩ := Dyadic.spec ho hn
  have hb := one_lt_pow₀ (by decide : 1 < 2) (NeZero.pos K).ne'
  have hk : 0 < rounds K n.size := Nat.succ_pos _
  have hx := fit (by omega : 0 < n) (NeZero.pos K)
  have hh := hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show height K n.size ≤ H K n.size by unfold H; omega))
  have h : Radix.Valid (H K n.size) (factor n) ((n-1)/factor n) := by
    have := Nat.div_add_mod (n-1) (factor n)
    exact ⟨hf,Nat.div_pos (by omega) hf,hl.trans hh,
      (Nat.div_le_self _ _).trans_lt (by omega),by omega⟩
  have h₀ : Space (H K n.size) (factor n) 0 := ⟨hf,h.fit,by positivity⟩
  have ht (P : Test) (hP : P ∈ xs) := target_lt hx (B.fits P hP)
  apply runs (after B) (B := base K) hb hk (aligned K n.size) hh h₀ ht
  intro miss
  exact Pre.compiled (B := base K) hb hk (aligned K n.size) hh hl h (B.runs n ho hw miss)

def plan : OddPlan (PC B) where
  K := Loader.table (ext (screen K W)) (device B).L (device B).q
  start := Loader.emit (.inl (Dyadic.state K false 1,W.start)) (lead K).val
  tree n := pad (setup K n) (if blocked W n then .halt false else inside B n)
  runs n ho := by
    obtain ⟨he,hr⟩ := load (K := K) W ho
    have hb : 0 < n.size := Nat.lt_size.mpr (by rw [pow_zero]; omega)
    have hh : setup K n = n.bits.tail.length + 3*((lead K).val ++
        Loader.data (ext (screen K W)) (Dyadic.state K false 1,W.start) n.bits.tail).length + 2 := by
      rw [he,packet_length,List.length_tail,Nat.size_eq_bits_len,setup]
      omega
    rw [hh,← hr]
    apply Loader.runs
    rw [hr,he]
    exact start B ho

variable {k : ℕ} (e : Addr (PC B ⊕ OddPlan.Extra) ≃ Fin (k+1))

theorem finite [Fintype A] (B : Tail K xs W V) :
    ∃ m, ∃ e : Addr (PC B ⊕ OddPlan.Extra) ≃ Fin (m+1),
      e (active (plan B).plan.start) = 0 := addresses _

theorem clock (ho : n%2 = 1) (c : Bits) :
    ((plan B).plan.machine e).v n c =
      front K W xs n + 2 + (if stop W xs n then 1 else (B.tree n).time c) := by
  change ((plan B).wrapped n).time c + 1 = _
  rw [OddPlan.wrapped,ite_eq_left ho,Tree.time]
  change (pad (setup K n) (if blocked W n then .halt false else inside B n)).time c + 1 + 1 = _
  cases h : blocked W n <;> cases hx : caught xs n <;> cases ht : hit n <;>
    simp only [front,stop,h,hx,ht,inside,endTree,time,Bool.or_false,Bool.or_true,
      Bool.false_eq_true,↓reduceIte,Tree.time] <;> omega

theorem accept (ho : n%2 = 1) (c : Bits) :
    ((plan B).plan.machine e).ans n c =
      (if stop W xs n then false else (B.tree n).accept c,[]) := by
  have ha (i : ℕ) (z : Tree) : (pad i z).accept c = z.accept c := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pad,Function.iterate_succ_apply',Tree.accept]; exact ih
  change (((plan B).wrapped n).accept c,[]) = _
  rw [OddPlan.wrapped,ite_eq_left ho,Tree.accept]
  cases h : blocked W n <;> cases hx : caught xs n <;> cases ht : hit n <;>
    simp [plan,stop,h,hx,ht,inside,endTree,ha,Tree.accept]

end
end BitRace.Replay.Composite.SquareTest
