import RaceStepClock

/-! 对全部阶段取并集。外面是同一批慢成功字，能同时约束验证和带重试制证。 -/
namespace BitRace.PlusTrace.Step
open Replay Finset

theorem margin {b : ℕ} (hb : 1024≤b) :
    2*b.size+12≤b ∧ 7*b≤8*rounds b := by
  have hh := Solo.log_control (by omega : 192≤b/2)
  have hl : b.size≤(b/2).size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Nat.lt_size_self (b/2)
    omega
  unfold rounds
  omega

theorem overhead {b : ℕ} (hb : 1024≤b) :
    64*(rounds b*((b+1)*(2^(rounds b+5)))) ≤ 2^(b-1) := by
  have hl := (margin hb).1
  have hh : rounds b ≤ 2^b.size := by
    have := Nat.lt_size_self b
    unfold rounds;omega
  apply (Nat.mul_le_mul_left 64 (Nat.mul_le_mul hh
    (Nat.mul_le_mul_right _ (show b+1≤2^b.size from Nat.lt_size_self b)))).trans
  rw [show 64=(2:ℕ)^6 by decide,←pow_add,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold rounds
  omega

variable {p : ℕ} [Fact p.Prime] {t : Tree} {l : Layout p} {s : Schedule p}

theorem density (hb : 1024≤p.size) (hw : Fold.pick p=p.size-1)
    (spec : Fold.Uniform p t) (l : Layout p) (s : Schedule p) :
    64*(rare t l s).card ≤ t.leaves.card := by
  rw [spec.card,hw]
  apply le_trans _ (overhead hb)
  apply Nat.mul_le_mul_left
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ range (rounds p.size), (p.size+1)*2^(rounds p.size+5) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have sub : near t l s i ⊆ t.leaves := (filter_subset _ _).trans (filter_subset _ _)
      have hr := roots (s.inc i hi') (s.unit i) (s.unit (i+1))
        (deltas l (rounds p.size-i)) (near t l s i)
        ((distinct spec hw (by omega)).mono (show (↑(near t l s i) : Set Bits) ⊆ ↑t.leaves from sub))
        (fun _ hz => (mem_filter.mp hz).2)
      apply hr.trans
      apply (Nat.mul_le_mul (capacity l _) (s.cap i hi')).trans
      rw [mul_assoc,mul_assoc,←pow_add,show 4=(2:ℕ)^2 by decide,←pow_add]
      exact Nat.mul_le_mul (by unfold rounds;omega) (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem most (hb : 1024≤p.size) (hw : Fold.pick p=p.size-1)
    (spec : Fold.Uniform p t) (l : Layout p) (s : Schedule p) :
    31*t.good.card ≤ 32*(t.good \ rare t l s).card := by
  have hr := density hb hw spec l s
  have h := spec.losses (by omega)
  have hm : 1≤Solo.scale p-1 := by unfold Solo.scale;omega
  have hh := (Nat.le_mul_of_pos_left _ hm).trans h
  have he := card_sdiff_add_card_eq_card (show t.good ⊆ t.leaves from filter_subset _ _)
  have hi := le_card_sdiff (t:=t.good) (s:=rare t l s)
  omega

end BitRace.PlusTrace.Step
