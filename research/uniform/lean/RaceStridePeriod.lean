import RaceStrideLedger

/-! 后半段与前半段具有相同的窗口序列，前后配对后可精确求和。 -/
namespace BitRace.PlusTrace.Turn.Stride
open Step Finset Replay

variable {b w k m p : ℕ} {g : Grid b}

structure Halves (g : Grid b) (k m : ℕ) : Prop where
  len : g.n=2*k
  middle : g.atBit k=m
  repeatAt : ∀ i ≤ k, g.atBit (k+i) = m+g.atBit i

theorem exactTotal (e : Halves g k m) : total g = 6*m*k := by
  have ht : g.atBit g.n=m+m := by rw [e.len,two_mul,e.repeatAt k le_rfl,e.middle]
  unfold total
  rw [e.len,two_mul,sum_range_add,←sum_add_distrib]
  calc
    _ = ∑ _ ∈ range k, 6*m := by
      apply sum_congr rfl
      intro i hi
      have hl : i+1≤k := mem_range.mp hi
      have hm := g.inc.monotone hl
      rw [e.middle] at hm
      unfold gain
      rw [ht,Nat.add_assoc k i 1,e.repeatAt _ hl]
      omega
    _ = _ := by rw [sum_const,card_range,smul_eq_mul,mul_comm]

def regular (hw : 0<w) (h : 2*(w*k)+4≤b) : Grid b where
  n := 2*k
  atBit i := w*i
  inc := fun _ _ ht => Nat.mul_lt_mul_of_pos_left ht hw
  last := by rw [mul_left_comm];exact h

theorem regularTotal (hw : 0<w) (h : 2*(w*k)+4≤b) :
    total (regular hw h)=6*w*k^2 := by
  rw [exactTotal (g:=regular hw h) (k:=k) (m:=w*k)
    ⟨rfl,rfl,fun i _ => Nat.mul_add w k i⟩]
  ring

def extra (k : ℕ) (h : 12*k+4≤b) : Grid b where
  n := 6*k
  atBit i := 6*(i/3)+if i%3=0 then 0 else if i%3=1 then 2 else 3
  inc := by intro i j hij;dsimp only;split_ifs <;> omega
  last := by split_ifs <;> omega

theorem extraTotal (h : 12*k+4≤b) : total (extra k h)=108*k^2 := by
  have e : Halves (extra k h) (3*k) (6*k) := by
    constructor
    · change 6*k=2*(3*k);omega
    · simp only [extra];split_ifs <;> omega
    · intro i _
      simp only [extra]
      split_ifs <;> omega
  rw [exactTotal e]
  ring

variable [Fact p.Prime] {S : Type} {P : Plan S} {c : Choice p}
  {hb : 36≤p.size} {h8 : p%8=5} {G : Grid p.size}

theorem manyHard (big : 4096≤p.size) (wide : Fold.pick p=p.size-1)
    (no : Step.rescue p=none) (spec : Step.Uniform p (P.tree p)) (C : Choice p)
    (e : Halves G k m) :
    ∃ A ⊆ (P.tree p).good, 31*(P.tree p).good.card ≤ 32*A.card ∧
      ∀ z ∈ A, ∀ H : Trace P p (plan hb h8 G) C z,
        6*m*k ≤ (P.tree p).time z + H.loss + tax p.size G.n := by
  refine ⟨_,sdiff_subset,most (plan hb h8 G) C big wide (original no spec),?_⟩
  intro z hz H
  rw [←exactTotal e]
  exact cost H (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2

end BitRace.PlusTrace.Turn.Stride
