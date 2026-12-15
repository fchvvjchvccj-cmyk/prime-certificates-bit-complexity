import BitRace.Replay.Composite.SquarePlan

namespace BitRace.Replay.Composite.SquareTest

open Radix Radix.Pre BitRace.Replay.Composite.Dyadic Columns
noncomputable section

variable {A V : Type} {K n k : ℕ} {xs : List Test} {W : Screen.Filter A}

def needed (xs : List Test) := 12*(59+74*(6*xs.length+19))

theorem bound (W : Screen.Filter A) (hK : 0 < K) (hb : 4*K ≤ n.size) (xs : List Test) :
    K*(front K W xs n + 3) ≤ (59+74*(6*xs.length+19))*n.size^2 := by
  let t := rounds K n.size
  let D := 36*H K n.size+2
  have hh := (bounds (by omega : 0 < 2*K) (by omega : 0 < n.size)).2.2
  have ht : K*t ≤ n.size := by unfold t rounds; rw [Nat.mul_add,mul_one]; nlinarith
  have ht' : 1 ≤ t := by unfold t rounds; omega
  have hd : D ≤ 74*n.size := by unfold D H height; omega
  have hl : setup K n+3 ≤ 59*n.size := by unfold setup H height; omega
  have h₁ : spent K xs n ≤ (6*xs.length)*t*D := by
    unfold spent cost
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    have he := Nat.mul_le_mul (tried_le n xs) (show 3*t+3 ≤ 6*t by omega)
    rw [show xs.length*(6*t) = 6*xs.length*t by ring] at he
    exact he
  have h₂ : division K n ≤ 19*t*D := by
    apply Nat.mul_le_mul_right
    change passes t n (factor n) ≤ 19*t
    unfold passes trips
    split <;> first | omega | split <;> omega
  have h₃ : front K W xs n+3 ≤ 59*n.size+(6*xs.length+19)*t*D := by
    rw [front,add_mul,add_mul]
    split <;> first | omega | split <;> omega
  calc
    _ ≤ K*(59*n.size+(6*xs.length+19)*t*D) := Nat.mul_le_mul_left _ h₃
    _ = 59*K*n.size+(6*xs.length+19)*(K*t)*D := by ring
    _ ≤ 59*n.size*n.size+(6*xs.length+19)*n.size*(74*n.size) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hd)
    _ = _ := by ring

theorem share (W : Screen.Filter A) (hK : needed xs ≤ K) (hb : 4*K ≤ n.size) :
    12*(front K W xs n + 3) ≤ n.size^2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 59+74*(6*xs.length+19) by omega)
  rw [← mul_assoc,mul_comm _ 12]
  exact (Nat.mul_le_mul_right _ hK).trans (bound W (by unfold needed at hK; omega) hb xs)

theorem short (W : Screen.Filter A) (hK : needed xs ≤ K) (hb : 4*K ≤ n.size) :
    front K W xs n + 3 < CM.V n.size := by
  have := share W hK hb
  have := CM.two_sq_lt_three_V (show 2048 ≤ n.size by unfold needed at hK; omega)
  omega

variable [NeZero K] [Fintype V] (B : Tail K xs W V)
  (e : Addr (PC B ⊕ OddPlan.Extra) ≃ Fin (k+1))

theorem reject (ho : n%2 = 1) (hK : needed xs ≤ K) (hb : 4*K ≤ n.size)
    (h : stop W xs n) (c : Bits) :
    ((plan B).plan.machine e).ans n c = (false,[]) ∧
    ((plan B).plan.machine e).v n c < CM.V n.size := by
  rw [accept B e ho,clock B e ho,ite_eq_left h,ite_eq_left h]
  exact ⟨rfl,short W hK hb⟩

theorem prime_credit (ho : n%2 = 1) (hp : n.Prime) (R : ℚ) :
    ((plan B).wrapped n).credit R = (B.tree n).credit R - (front K W xs n + 1 : ℚ) := by
  have hc (i : ℕ) (t : Tree) : (pad i t).credit R = t.credit R - i := by
    induction i with
    | zero => simp [pad]
    | succ i ih =>
      rw [pad,Function.iterate_succ_apply',Tree.credit]
      unfold pad at ih
      rw [ih]
      push_cast
      ring
  rw [OddPlan.wrapped,ite_eq_left ho,Tree.credit]
  obtain ⟨h₁,h₂⟩ := Dyadic.safe hp ho W
  simp [plan,inside,endTree,front,h₁,h₂,safe hp,hc]
  ring

theorem exact (hK : needed xs ≤ K) :
    AllNonprimes ((plan B).plan.machine e) ↔
      ∃ b₀ ≥ 4*K, ∀ n : ℕ, n%2 = 1 → b₀ ≤ n.size → ¬ n.Prime →
        stop W xs n = false → ∀ z ∈ (B.tree n).leaves,
        front K W xs n + (B.tree n).ticks z + z.length + 3 < CM.V n.size := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨max a (4*K),by omega,fun n ho hb hp hw z hz => ?_⟩
    have hv := h n.size (by omega) n hp rfl z
    rw [clock B e ho,hw,Tree.time_ticks hz] at hv
    simp only [Bool.false_eq_true,↓reduceIte] at hv
    omega
  · rintro ⟨a,ha,h⟩
    refine ⟨a,?_⟩
    rintro b hb n hp rfl c
    by_cases ho : n%2 = 1
    · by_cases he : stop W xs n = true
      · exact (reject B e ho hK (by omega) he c).2
      obtain ⟨z,hz,hc⟩ := (B.tree n).dominated c
      have := h n ho hb hp (Bool.eq_false_iff.mpr he) z hz
      rw [Tree.time_ticks hz] at hc
      rw [clock B e ho,ite_eq_right he]
      omega
    · have he := ((plan B).even_limit (n := n) (by omega)
        (fun eq => hp (eq.symm ▸ Nat.prime_two)) c).2
      change ((plan B).wrapped n).time c + 1 < _
      have := short W hK (ha.trans hb)
      unfold needed at hK
      unfold front setup at this
      omega

end
end BitRace.Replay.Composite.SquareTest
