import BitRace.Replay.StretchCoupon
import Mathlib.Data.Nat.Choose.Basic

/-! A short elementary dyadic bound for the common multiple of all
small moduli. Pascal recursion supplies the missing upper half. No
prime-number asymptotics, valuation formula or external lcm estimate. -/
namespace BitRace.PowerClass.Stretch.Dense

def Covers (L u : ℕ) := ∀ h : ℕ, 0 < h → h ≤ u → h ∣ L

theorem upper {L a n h : ℕ} (cover : Covers L a) (pos : 0<h) (left : n < h+a) (right : h ≤ n) :
    h ∣ L*n.choose a := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    cases a with
    | zero => omega
    | succ a =>
      by_cases final : h=n+1
      · subst h
        obtain ⟨v,eq⟩ := cover (a+1) (by omega) le_rfl
        refine ⟨n.choose a * v,?_⟩
        rw [eq,← mul_assoc (n+1),Nat.add_one_mul_choose_eq]
        ring
      · have shorter : Covers L a := fun k pk le => cover k pk (by omega)
        rw [Nat.choose_succ_succ,mul_add]
        exact dvd_add (ih shorter (by omega) (by omega)) (ih cover (by omega) (by omega))

theorem row (m a : ℕ) : (m+1).choose a ≤ 2^m := by
  induction m generalizing a with
  | zero =>
    rcases a with _|(_|a)
    · decide
    · decide
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
  | succ m ih =>
    cases a with
    | zero => rw [Nat.choose_zero_right];exact pow_pos (by decide : 0 < (2:ℕ)) (m+1)
    | succ a =>
      rw [Nat.choose_succ_succ,pow_succ,mul_two]
      exact Nat.add_le_add (ih a) (ih (a+1))

theorem dyadic (u : ℕ) (hu : 0<u) : ∃ L, 0<L ∧ L<2^(2*u) ∧ Covers L u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases first : u=1
    · subst u
      exact ⟨1,by decide,by decide,fun h hp le => by rw [show h=1 by omega]⟩
    let a := u/2
    let t := u-a
    have split : a ≤ t ∧ t<u ∧ 0<t ∧ a ≤ u ∧ 2*t+(u-1) ≤ 2*u := by
      unfold t a
      omega
    obtain ⟨L,hl,small,covers⟩ := ih t split.2.1 split.2.2.1
    have above : u.choose a ≤ 2^(u-1) := by
      simpa only [Nat.sub_add_cancel hu] using row (u-1) a
    have cp := Nat.choose_pos split.2.2.2.1
    refine ⟨L*u.choose a,Nat.mul_pos hl cp,?_,?_⟩
    · apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small cp)
      apply le_trans (Nat.mul_le_mul_left _ above)
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) split.2.2.2.2
    · intro h hp le
      by_cases near : h ≤ t
      · exact (covers h hp near).trans (Nat.dvd_mul_right _ _)
      · exact upper (fun k pk ka => covers k pk (ka.trans split.1)) hp
          (by unfold t at near;omega) le

end BitRace.PowerClass.Stretch.Dense

/-! Any network assembled with lcm must contain a large primary leaf
if its terminal comparison needs a large aggregate modulus. Cross tests,
coordination and free leaves are not charged by this lower bound. -/
namespace BitRace.PowerClass.Stretch.Dense

def invoice (K h N : ℕ) := batchCost (h*(3*K+1)+K+2) N

variable {K N h m n b d t H : ℕ}

theorem scaling (fit : b ≤ K*N) :
    12*h*b^2 ≤ K * invoice K h N := by
  have square := Nat.pow_le_pow_left fit 2
  have width : 3*h*K ≤ h*(3*K+1)+K+2+1 := by
    rw [mul_add h,mul_one,show 3*h*K=h*(3*K) by ring]
    omega
  have rate := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 4 width)
  calc
    _ ≤ 12*h*(K*N)^2 := Nat.mul_le_mul_left _ square
    _ = K*(N*(4*(3*h*K)*N)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left K (Nat.mul_le_mul (by omega)
      (rate.trans (Nat.le_add_right _ 4)))

theorem oversize (hk : 0<K) (fit : b ≤ K*N) (wide : K ≤ h) :
    12*b^2 ≤ invoice K h N := by
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [← mul_assoc,mul_comm K]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 wide)).trans (scaling fit)

inductive Paid (b K d t : ℕ) : ℕ → Prop where
  | free {h : ℕ} (pos : 0<h) (small : h≤d) : Paid b K d t h
  | full {h N : ℕ} (pos : 0<h) (fit : b≤K*N)
      (charge : invoice K h N ≤ t) : Paid b K d t h
  | join {h m : ℕ} (l : Paid b K d t h) (r : Paid b K d t m) :
      Paid b K d t (Nat.lcm h m)

theorem Paid.share (paid : Paid b K d t H) (hk : 0<K) (cheap : t<12*b^2)
    (small : d<K) (cover : Covers n (K-1)) : 0 < H ∧ H ∣ n := by
  induction paid with
  | free pos cap => exact ⟨pos,cover _ pos (by omega)⟩
  | @full h N pos fit charge =>
    have lt : h<K := by
      by_contra! wide
      exact cheap.not_ge ((oversize hk fit wide).trans charge)
    exact ⟨pos,cover _ pos (by omega)⟩
  | join _ _ a c => exact ⟨Nat.lcm_pos a.1 c.1,Nat.lcm_dvd a.2 c.2⟩

theorem barrier (paid : Paid b K d t H) (hk : 1<K) (large : 8*K ≤ b)
    (small : d<K) (terminal : b ≤ 4*H.size) : 12*b^2 ≤ t := by
  by_contra! cheap
  obtain ⟨L,pos,cap,cover⟩ := dyadic (K-1) (by omega)
  have div := (paid.share (by omega) cheap small cover).2
  have lim : H.size ≤ 2*(K-1) := Nat.size_le.mpr ((Nat.le_of_dvd pos div).trans_lt cap)
  omega

theorem first_bound : 12*(131072:ℕ)^2 = 206158430208 := by decide +kernel

end BitRace.PowerClass.Stretch.Dense

/-! Apply the arithmetic obstruction to arbitrary first-halting price
functions on the actual replay tree. Selection of a separate shape per
accepted sample does not help because each accepted leaf pays in full. -/
namespace BitRace.PowerClass.Stretch.Dense
open Replay

def Hit (K d b t : ℕ) := ∃ H, Paid b K d t H ∧ b ≤ 4*H.size

variable {K d b v : ℕ}

theorem no_weighted (hk : 1<K) (large : 8*K≤b) (small : d<K) (budget : v ≤ b^2)
    (T : Tree) (cost : Bits → ℕ)
    (hard : ∀ z ∈ T.leaves, T.accept z = true → Hit K d b (cost z)) :
    ¬ T.leaves.sum (fun z => weight z * (cost z : ℚ)) <
        (v:ℚ) * (T.leaves.filter fun z => T.accept z = true).sum weight := by
  apply not_lt_of_ge
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  have good : 0 ≤ weight z := by unfold weight;positivity
  split
  · rename_i hit
    obtain ⟨H,paid,terminal⟩ := hard z hz hit
    have cap := barrier paid hk large small terminal
    rw [mul_comm (v:ℚ)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) good
  · rw [mul_zero]
    exact mul_nonneg good (Nat.cast_nonneg _)

theorem no_replay {t : ℕ} (hk : 1<K) (large : 8*K≤b) (small : d<K)
    (budget : v ≤ b^2) (hard : Hit K d b t) : v < t := by
  obtain ⟨H,paid,terminal⟩ := hard
  have cap := barrier paid hk large small terminal
  have grow : 0 < b^2 := pow_pos (by omega : 0<b) _
  omega

end BitRace.PowerClass.Stretch.Dense
