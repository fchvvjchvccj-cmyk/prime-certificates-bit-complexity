import BitRace.Replay.RootWidth

/-! 允许任意正整数个因子。最浅两层混排，只按实际叶深之和计入约数损失。 -/

namespace BitRace.ShortOrder.Triples
open Finset
open scoped Pointwise

variable {p b d H B Q w h r D k j t : ℕ} {A : Finset ℕ} {c : ZMod p}

def depthSum (h k : ℕ) := (h+2)*k-2^(h+1)

theorem depthSum_spec (lo : 2^h ≤ k) : depthSum h k + 2^(h+1) = (h+2)*k := by
  apply Nat.sub_add_cancel
  rw [pow_succ',add_mul]
  exact (Nat.mul_le_mul_left _ lo).trans (Nat.le_add_left _ _)

theorem depthSum_add {i : ℕ} (a : 2^h ≤ i) (b : 2^h ≤ j) :
    depthSum (h+1) (i+j) = depthSum h i + depthSum h j + (i+j) := by
  have lo : 2^(h+1) ≤ i+j := by rw [pow_succ];omega
  have e := depthSum_spec lo
  have f := depthSum_spec a
  have g := depthSum_spec b
  rw [pow_succ 2 (h+1)] at e
  nlinarith only [e,f,g]

theorem Light.balanced (a : Light p d H B c A) (lo : 2^h ≤ k) (hi : k ≤ 2^(h+1)) :
    Light p d (H^k) (B^k) (c^k) (A^k) ∧
      A.card^k ≤ B^depthSum h k*(A^k).card := by
  induction h generalizing k with
  | zero =>
    have hk : k = 1 ∨ k = 2 := by norm_num at lo hi;omega
    rcases hk with rfl|rfl
    · simp [depthSum,a]
    · norm_num [sq,depthSum]
      exact ⟨a.mul a,a.growth a⟩
  | succ h ih =>
    let i := k/2
    let j := k-i
    rw [pow_succ 2] at lo hi
    have le : 2^h ≤ i := by unfold i;omega
    have ge : 2^h ≤ j := by unfold j i;omega
    have ub : k ≤ 2^(h+1)*2 := by rw [pow_succ];omega
    obtain ⟨a₁,b₁⟩ := ih le (by unfold i;omega)
    obtain ⟨a₂,b₂⟩ := ih ge (by unfold j i;omega)
    have eq : k=i+j := by unfold j i;omega
    rw [eq,pow_add,pow_add,pow_add,pow_add,pow_add,depthSum_add le ge]
    refine ⟨a₁.mul a₂,(Nat.mul_le_mul b₁ b₂).trans ?_⟩
    rw [mul_mul_mul_comm,pow_add B (depthSum h i+depthSum h j),pow_add,pow_add,
      mul_assoc (_*_)]
    exact Nat.mul_le_mul_left _ (a₁.growth a₂)

end BitRace.ShortOrder.Triples
