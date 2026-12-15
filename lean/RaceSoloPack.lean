import RaceSoloTree

/-! 从普通随机位得到短区间。失败集中的大约数个数部分由均值控制，
    其余部分的乘积按二叉树计数。 -/
namespace BitRace.PlusTrace.Solo
open Finset

def tax (b : ℕ) := b.size+4
def word (b s : ℕ) := (b-1)/2^s
def gate (b e s : ℕ) :=
  decide (e+(tax b+2*tax b*s)*2^s ≤ word b s*2^s)

variable {p n s b e : ℕ} {c : Job}

theorem word_le (b s : ℕ) : word b s ≤ b-1 := Nat.div_le_self _ _

theorem word_pos (hg : gate b e s=true) : 0<word b s := by
  have hh : 0<tax b+2*tax b*s := by unfold tax;omega
  have hv := Nat.mul_pos hh (by positivity : 0<2^s)
  rw [gate,decide_eq_true_eq] at hg
  exact Nat.pos_of_mul_pos_right (by omega : 0<word b s*2^s)

theorem cheap [Fact p.Prime] (h : Valid p c) (hg : gate p.size c.E.size s=true)
    (B : Finset ℕ) (hb : B ⊆ bad p c (2^word p.size s))
    (hc : ∀ a ∈ B, tau a ≤ 2^(2*tax p.size)) (hl : 2^(p.size-1)<p) :
    2*scale p*B.card ≤ 2^word p.size s := by
  let w := word p.size s
  let t := tax p.size
  have hx : (2^w)^(2^s)<p := by
    rw [← pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)) hl
  have hj := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) (word_le p.size s)) hl
  have hs := tree s h.period B (fun _ ha => (mem_filter.mp (hb ha)).1) hc
    (fun _ ha => ((bad_spec h hj).mp (hb ha)).2) hx
  have ht : 2*scale p ≤ 2^t := by
    rw [show t=p.size.size+4 from rfl,pow_add,scale]
    have := Nat.lt_size_self p.size
    omega
  apply (Nat.pow_le_pow_iff_left (by positivity : (2:ℕ)^s≠0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left ht _) hs).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.lt_size_self c.E).le)).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [gate,decide_eq_true_eq] at hg
  change t*2^s+(2*t*(s*2^s)+c.E.size) ≤ w*2^s
  rw [show t*2^s+(2*t*(s*2^s)+c.E.size)=c.E.size+(t+2*t*s)*2^s by ring]
  exact hg

theorem packed [Fact p.Prime] (h : Valid p c) (hg : gate p.size c.E.size s=true)
    (hl : 2^(p.size-1)<p) :
    scale p*(bad p c (2^word p.size s)).card ≤ 2^word p.size s := by
  let w := word p.size s
  let S := bad p c (2^w)
  let H := fun a => tau a ≤ 2^(2*tax p.size)
  have hh : 2*scale p*(w+1) ≤ 2^(2*tax p.size) := by
    have ht := Nat.lt_size_self p.size
    have hw : w ≤ p.size-1 := word_le _ _
    have hm := h.large
    have hv := Nat.size_pos.mpr (by omega : 0<p)
    rw [mul_comm 2 (tax _),pow_mul,sq,tax,pow_add]
    unfold scale
    exact Nat.mul_le_mul (by omega) (by omega)
  have hr := cheap h hg (S.filter H) (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2) hl
  have he : 2*scale p*(S.filter (fun a => ¬H a)).card ≤ 2^w := by
    apply expensive
    · exact (filter_subset _ _).trans (filter_subset _ _)
    · intro a ha
      exact hh.trans (le_of_not_ge (mem_filter.mp ha).2)
  change scale p*S.card ≤ 2^w
  rw [← card_filter_add_card_filter_not H,mul_add]
  rw [mul_assoc] at he hr
  change 2*(scale p*(S.filter H).card) ≤ 2^w at hr
  omega

end BitRace.PlusTrace.Solo
