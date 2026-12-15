import tools.e3.Request

/-! 合数上的布尔接口、可达分支和有条件的整机计时下界。 -/
namespace BitRace.Replay.Composite.Request

open BitRace.EF.Criterion BitRace.ShortOrder BitRace.WordScan
open Spaced

variable {n a q e f c k : ℕ} {auth : ℕ → Bool} {l : List ℕ} {seen : Bool} {S : Type}

theorem on_composites (B : Backend S) (hn : ¬ n.Prime)
    (safe : ∀ q, auth q = true → Nat.Prime q) :
    Prefix.Implements B auth n ↔ ∀ z : Bits, z.length = WordScan.width n.size → B.yes n z = false := by
  have no (x : ℕ) (r : List ℕ) : (Prefix.test auth n x r).yes = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => hn (Prefix.sound safe h)
  constructor
  · intro h z hz
    obtain ⟨l,_,eq⟩ := h z hz
    exact eq.trans (no _ _)
  · intro h z hz
    exact ⟨[],fun hp => (hn hp).elim,(h z hz).trans (no _ _).symm⟩

theorem retained (hq : q.Prime) (hk : k ∣ e) (hf : f ∣ k)
    (hd : q ∣ e) (hu : f ∣ e/q) (miss : ¬ k ∣ e/q) : f*q ∣ k := by
  obtain ⟨r,hr⟩ := hk
  have hqr : ¬ q ∣ r := by
    rintro ⟨t,ht⟩
    apply miss
    rw [hr,ht,mul_left_comm,Nat.mul_div_cancel_left _ hq.pos]
    exact dvd_mul_right _ _
  have hh := Nat.mul_dvd_mul_right hu q
  rw [Nat.div_mul_cancel hd] at hh
  obtain ⟨s,hs⟩ := hf
  rw [hs] at hr ⊢
  have fp : 0 < f := by
    by_contra! h
    rw [show f = 0 by omega,zero_mul] at hs
    rw [show f = 0 by omega,zero_mul,zero_mul] at hr
    simp [hs,hr] at miss
  rw [hr,mul_assoc] at hh
  exact Nat.mul_dvd_mul_left _ (hq.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left fp).mp hh) |>.resolve_right hqr)

theorem low_scan (hn : 1 < n) (safe : ∀ q, auth q = true → Nat.Prime q)
    (hk : k = orderOf (a : ZMod n)) (hp : 0 < k) (hs : k^2 ≤ n)
    (he : k ∣ e) (hf : f ∣ k) :
    (Prefix.scan auth n a l e f c seen).gcd = none := by
  have pow (j : ℕ) : a^j%n = 1 ↔ k ∣ j := by
    rw [hk,orderOf_dvd_iff_pow_eq_one,power_one_iff,Nat.ModEq,Nat.mod_eq_of_lt hn]
  induction l generalizing e f c seen with
  | nil =>
    have small : ¬ Prefix.Long n f := fun h =>
      (Prefix.long_enough h).not_ge ((Nat.pow_le_pow_left (Nat.le_of_dvd hp hf) 2).trans hs)
    rw [Prefix.scan,ite_eq_right small]
    split <;> rfl
  | cons q l ih =>
    have small : ¬ Prefix.Long n f := fun h =>
      (Prefix.long_enough h).not_ge ((Nat.pow_le_pow_left (Nat.le_of_dvd hp hf) 2).trans hs)
    rw [Prefix.scan,ite_eq_right small]
    split
    case isFalse => rfl
    simp only [Binary.value,Prefix.withPower,Prefix.withCheck]
    split
    case isFalse => rfl
    next allow =>
      split
      next h => exact ih ((pow _).mp h) hf
      next h =>
        split
        next good => exact ih he (retained (safe q good) he hf allow.2.1 allow.2.2 ((pow _).not.mp h))
        next => rfl

theorem low_test (hn : 1 < n) (safe : ∀ q, auth q = true → Nat.Prime q)
    (unit : a^(n-1)%n = 1) (hs : orderOf (a : ZMod n)^2 ≤ n) :
    (Prefix.test auth n a l).gcd = none := by
  have hd : orderOf (a : ZMod n) ∣ n-1 := by
    apply orderOf_dvd_of_pow_eq_one
    apply power_one_iff.mpr
    rwa [Nat.ModEq,Nat.mod_eq_of_lt hn]
  rw [Prefix.test]
  split
  · exact low_scan hn safe rfl (Nat.pos_of_dvd_of_pos hd (by omega)) hs hd (one_dvd _)
  · rfl

def sample (n : ℕ) := List.replicate (WordScan.width n.size) false

theorem family (m b : ℕ) [NeZero m] :
    ∃ p n : ℕ, b+256 < p ∧ p < n.size ∧ n = rep 256 p ∧
      n%2 = 1 ∧ ¬ n.Prime ∧ Dyadic.blocked (guard m) n = false ∧ Dyadic.hit n = false ∧
      let a := OrderSample.base (sample n)
      1 < a ∧ a < n ∧ a^(n-1)%n = 1 ∧
      (∀ (auth : ℕ → Bool) (l : List ℕ), (∀ q, auth q = true → Nat.Prime q) →
        (Prefix.test auth n a l).gcd = none) ∧
      ∀ (z : Bits) (auth : ℕ → Bool) (l : List ℕ),
        z.length = WordScan.width n.size → Prefix.Covers n auth l →
          ∃ j rest, (Prefix.test auth n (OrderSample.base z) l).powers = j::rest ∧
            n.size ≤ 2*Binary.calls j+3 := by
  obtain ⟨p,n,hl,hi,he,ho,hn,hb,_,hh,_,ha,hx,hy,hr,hu⟩ :=
    Spaced.family m 1 (b+256) (by decide)
  change n = rep 256 p at he
  refine ⟨p,n,hl,hi,he,ho,hn,hb,hh,?_⟩
  dsimp only [sample]
  rw [zeros]
  refine ⟨ha,hx,hy,fun auth l safe => low_test (by omega) safe hy ?_,?_⟩
  · exact (Nat.pow_le_pow_right (show 0 < orderOf ((↑(2^ShortWord.width n.size : ℕ)) : ZMod n) by omega) (by decide : 2 ≤ 3)).trans hu
  intro z auth l len h
  obtain ⟨pos,lt⟩ := OrderSample.base_small (p := n) (by omega) (z := z)
    (len.trans_le (WordScan.width_small (by omega)))
  subst n
  exact full_first (by omega) (by omega) h pos lt

/-- 对同一字上的实际后端工时提出假设。无需假定别的字走过耗时路径。 -/
theorem over_budget (B : Backend S) (m b J C : ℕ) [NeZero m]
    (paid : ∀ p n : ℕ, b < p → p < n.size → n = rep 256 p →
      n%2 = 1 → ¬ n.Prime → Dyadic.blocked (guard m) n = false → Dyadic.hit n = false →
        ∃ q N : ℕ, q.Prime ∧ q ∣ n-1 ∧ n.size ≤ J*N ∧
          Binary.calls ((n-1)/q)*(16*J*N^2) ≤ B.work n (sample n)) :
    ∃ n : ℕ, b < n.size ∧ n%2 = 1 ∧ ¬ n.Prime ∧ ¬ B.Deadline n C ∧
      let w := sample n ++ [false]
      w.length ≤ budget n.size ∧ (B.tree n).accept w = false ∧
        CM.V n.size+C < (B.tree n).time w+1 := by
  obtain ⟨p,n,hl,hi,he,ho,hn,hb,hh,_⟩ := family m (b+2*J+C)
  obtain ⟨q,N,hq,hd,hN,hw⟩ := paid p n (by omega) hi he ho hn hb hh
  have hj : J ≤ Binary.calls ((n-1)/q) := by
    subst n
    have := first_cost (by omega : 3 ≤ p) hq hd
    dsimp only at this
    omega
  have hbill : 16*n.size^2 ≤ B.work n (sample n) := calc
    _ ≤ 16*(J*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 2)
    _ = J*(16*J*N^2) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ hj).trans hw
  have hv := (CM.V_le_U n.size).trans (CM.U_le_square (by omega))
  have hs : n.size ≤ n.size^2 := Nat.le_self_pow (by decide) _
  have len : (sample n).length = WordScan.width n.size := List.length_replicate ..
  obtain ⟨bad,time,hbudget⟩ := B.probe n _ len
  refine ⟨n,by omega,ho,hn,fun h => ?_,hbudget,bad,?_⟩
  · have := h _ len
    omega
  · omega

end BitRace.Replay.Composite.Request
