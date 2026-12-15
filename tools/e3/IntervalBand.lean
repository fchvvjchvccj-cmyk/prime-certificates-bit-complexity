import tools.e3.IntervalStep

/-! 段内允许损失一个固定的精度因子。 -/
namespace BitRace.Replay.Composite.DuoStop.Growing.Interval

open Finset
noncomputable section
variable {S T : Finset ℕ} {q Q l y L d t : ℕ}
variable {B : ℕ}

def Accurate (y L : ℕ) (S : Finset ℕ) (l B : ℕ) : Prop :=
  ∀ d t : ℕ, 0 < d → clean S d → d*2^(B+l*t) ≤ L →
    2^t*err y L S d ≤ L*density S

theorem block (prev : Accurate y L S l B)
    (h : ∀ q ∈ S, Nat.Prime q) (k : Band T (2^l)) (dis : Disjoint S T)
    (hd : 0 < d) (good : clean (S ∪ T) d) (room : d*2^(B+l*t) ≤ L) :
    2^t*err y L (S ∪ T) d ≤ 2*loss T*(L*density S) := by
  induction T using Finset.induction_on generalizing d t with
  | empty =>
    rw [union_empty] at good ⊢
    have z := prev d t hd good room
    have m : 0 ≤ (L:ℝ)*density S := mul_nonneg (by positivity) (density_pos h).le
    rw [loss,prod_empty,mul_one]
    linarith
  | @insert q T fresh ih =>
    obtain ⟨pr,lt,_⟩ := k _ (mem_insert_self q T)
    have k' : Band T (2^l) := fun a ha => k a (mem_insert_of_mem ha)
    have dis' : Disjoint S T := dis.mono_right (subset_insert _ _)
    have ns : q ∉ S := fun a => disjoint_left.mp dis a (mem_insert_self _ _)
    have g : clean S d := fun a m => good a (mem_union_left _ m)
    cases t with
    | zero =>
      have e := prev d 0 hd g room
      rw [pow_zero,one_mul] at e ⊢
      exact loose h (fun a m => (k a m).1) dis e
    | succ t =>
      rw [union_insert] at good ⊢
      have qd := good q (mem_insert_self _ _)
      have g' : clean (S ∪ T) d := fun a m => good a (mem_insert_of_mem m)
      have nq : q ∉ S ∪ T := by simp [ns,fresh]
      have more : clean (S ∪ T) (q*d) := by
        intro a m
        have pa : Nat.Prime a := (mem_union.mp m).elim (h a) (fun v => (k' a v).1)
        have ne : a ≠ q := fun eq => nq (eq ▸ m)
        exact ((Nat.coprime_primes pa pr).mpr ne).mul_right (g' a m)
      have space : q*d*2^(B+l*t) ≤ L := by
        rw [Nat.mul_succ,← add_assoc,pow_add] at room
        calc
          _ ≤ 2^l*d*2^(B+l*t) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lt.le)
          _ = d*(2^(B+l*t)*2^l) := by ring
          _ ≤ _ := room
      have a := ih k' dis' hd g' room
      have b := ih k' dis' (Nat.mul_pos pr.pos hd) more space
      rw [loss,prod_insert fresh,show (2:ℝ)*((1+2/(q:ℝ))*_) * (L*density S) =
        (1+2/(q:ℝ))*(2*loss T*(L*density S)) by unfold loss;ring]
      exact split_bound (by positivity) (err_insert nq qd) a b

end
end BitRace.Replay.Composite.DuoStop.Growing.Interval
