import LucasOrbitChain
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! 固定控制容量下，交付次数乘以位长平方的定量下界。 -/
namespace BitRace.EF.Criterion.LucasOrbitCost
open Finset Sweep LucasSweep LucasLocal
variable {p b K N m H s q : ℕ}

private theorem room (hq : 32 ≤ q) : 68*q*q ≤ 2^(q-2) := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q h ih =>
    rw [show q+1-2 = q-2+1 by omega,pow_succ]
    nlinarith

theorem exceptional (hq : 32 ≤ q) (lo : 16*q ≤ b) (hi : b < 16*(q+1))
    (top : K*m ≤ 4*q) (s : ℕ) :
    loss b (4*q) (2^(s*(q/s))) (2^(b+1-3*q)) ((2^K)^m) ≤ 2^(b-q) := by
  have x : 2^(s*(q/s))*2^(b+1-3*q) ≤ 2^(b+1-2*q) := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have := Nat.mul_div_le q s
    omega
  have y : (2^(4*q)-1)*(2*(2^K)^m)^2 ≤ 2^(b+1-2*q) := by
    apply (Nat.mul_le_mul_right _ (Nat.sub_le (2^(4*q)) 1)).trans
    rw [← pow_mul,← pow_succ',← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have z : b*(4*q) ≤ 2^(q-2) :=
    (show b*(4*q) ≤ 68*q*q by nlinarith [show b ≤ 17*q by omega]).trans (room hq)
  unfold loss
  rw [← mul_assoc]
  apply (Nat.mul_le_mul z (Nat.add_le_add x y)).trans
  rw [← two_mul,← pow_succ',← pow_add,show q-2+(b+1-2*q+1) = b-q by omega]

variable {Q : Type} [Fintype Q] (d : Codec K) (P : Policy Q (bits K))

/-- 至多四段可以免单。其余每段都贡献一个完整的二次量级，
即使分段完全自适应，且每个端点的冗余选择可以任意改变。 -/
theorem rate [Fact p.Prime] (R : ℕ → ZMod p) (unit : ∀ a, R a ≠ 0)
    (hp : p % 4 = 3) (low : 2^(b-1) ≤ p) (up : p < 2^b)
    (hb : 512 ≤ b) (eq : q = b/16) (cut : 3*q ≤ K*m) (top : K*m ≤ 4*q)
    (free : K*H ≤ 2*q) (hm : m ≤ N) (hR : 4*p ≤ (2^K)^N)
    (hs : Fintype.card Q + 1 ≤ 2^s) (pos : 0 < s) :
    ∃ S ⊆ Icc 1 (p/2), S.Nonempty ∧ p/2 ≤ #S + 2^(b-q) ∧
      ∀ v ∈ S, ∀ c T, Chain d R P N H v b c T →
        (c-4)*b^2 ≤ 25*s*T := by
  have hq : 32 ≤ q := by omega
  have hh : H ≤ m := by
    by_contra! h
    have := Nat.mul_le_mul_left K h.le
    omega
  have ha : 2*p ≤ 2^(b+1-3*q)*(2^K)^m := by
    apply (Nat.mul_le_mul_left 2 up.le).trans
    rw [← pow_mul,← pow_add,← pow_succ']
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  obtain ⟨S,sub,card,hard⟩ := adaptive d R P hp unit hs hm hh hR ha b (4*q) (q/s)
  have size := card.trans (Nat.add_le_add_left (exceptional hq (by omega) (by omega) top s) _)
  have big : 4*2^(b-q) ≤ p := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans low
  have non : 0 < 2^(b-q) := by positivity
  refine ⟨S,sub,card_pos.mp (by omega),size,?_⟩
  intro v hv c T run
  have h := hard v hv c T run
  have n : b/(4*q+1) ≤ 4 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*q+1)).mpr (by omega)
  have depth : 12*q ≤ distance (bits K) H m := by
    unfold distance bits
    have he : K*(m+1-H) = K*m + K - K*H := by rw [Nat.mul_sub,Nat.mul_succ]
    have h' : q ≤ K*(m+1-H) := by omega
    nlinarith only [h',Nat.zero_le (m+1-H)]
  have wide : b^2 ≤ 25*s*((q/s+1)*distance (bits K) H m) := by
    have t := Nat.mul_le_mul (Nat.lt_mul_div_succ q pos).le depth
    nlinarith [show b ≤ 17*q by omega]
  calc
    _ ≤ (c-b/(4*q+1))*(25*s*((q/s+1)*distance (bits K) H m)) :=
      Nat.mul_le_mul (Nat.sub_le_sub_left n _) wide
    _ = 25*s*((c-b/(4*q+1))*((q/s+1)*distance (bits K) H m)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem infinite (M : ℕ) : ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 4 = 3 := by
  obtain ⟨p,hp,pr,h⟩ := Nat.forall_exists_prime_gt_and_modEq M
    (by decide : 4 ≠ 0) (by decide : Nat.Coprime 3 4)
  exact ⟨p,hp,pr,h⟩

end BitRace.EF.Criterion.LucasOrbitCost
