import BitRace.Replay.SkewFrame

/-! 提取、比较与回退的双栈时钟。尾幂只用于后置条件，未作为额外轨道交付。 -/

namespace BitRace.Frame.Factor.Half.Skewed
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Marked.MontGuard

variable {K n X q : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K} {S : Type}

def lead (K n q : ℕ) := q^front (count n q) (block K q)
def lastPow (K n q : ℕ) := q^tail (count n q) (block K q)
def top (K n q : ℕ) := q^(count n q%(3*block K q))*unitPart n q

theorem window (hk : 16384 ≤ K) (hq : q.Prime) (small : q ≤ 2^21) :
    0 < block K q ∧ q^(3*block K q) < 2^K ∧ 2^16256 ≤ q^(3*block K q) := by
  have s : q^6 ≤ 2^128 :=
    (Nat.pow_le_pow_left small _).trans (by rw [← pow_mul];decide)
  obtain ⟨hj,l,u⟩ := window_aux (l:=16256) (c:=128) (by decide) hk
    (one_lt_pow₀ hq.one_lt (by decide : (6:ℕ)≠0)) s
  rw [block,← mul_assoc,show (3:ℕ)*2=6 by decide,pow_mul]
  exact ⟨by omega,l,u⟩

theorem decomposition (hk : 16384 ≤ K) (hq : q.Prime) (small : q ≤ 2^21) (hn : 1<n) :
    n-1=lead K n q*lastPow K n q*rest n q ∧ root n q ≤ lead K n q ∧
    lead K n q ≤ lastPow K n q^2 := by
  obtain ⟨_,eq,_,hi,le,_⟩ := split_exp (count n q) (block K q)
    (even_two_mul _) (window hk hq small).1
  refine ⟨?_,Nat.pow_le_pow_right hq.pos le,?_⟩
  · unfold lead lastPow rest
    rw [← mul_assoc,← pow_add,← pow_add,eq]
    exact (spec hq hn).1
  · unfold lead lastPow
    rw [← pow_mul,mul_comm _ 2]
    exact Nat.pow_le_pow_right hq.pos hi

theorem qualifies (hk : 16384 ≤ K) (hq : q.Prime) (small : q ≤ 2^21)
    (hn : 1<n) (lt : rest n q < lead K n q) :
    ShortOrder.Skew.Fits n q (front (count n q) (block K q))
      (tail (count n q) (block K q)) (rest n q) := by
  have h := decomposition hk hq small hn
  have o := (split_exp (count n q) (block K q) (even_two_mul _) (window hk hq small).1).2.2.1
  refine ⟨hq,hn,h.1,?_,o,lt⟩
  by_contra! e
  have he : lastPow K n q=1 := by rw [lastPow,Nat.eq_zero_of_le_zero e,pow_zero]
  have up := h.2.2
  rw [he,one_pow] at up
  have := (square hq hn).2.1
  omega

def output (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) (N n X q : ℕ) :=
  nextFrame e d N (top K n q) (rest n q) n (lead K n q) X

def price (K n q : ℕ) :=
  bill K (limbs n.size K) (count n q/(3*block K q)) +
    Sweep.cost (wide K) (limbs n.size K)

theorem bound (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (hq : q.Prime) (small : q ≤ 2^21)
    (hn : 1<n) : 512*(price K n q+8) ≤ n.size^2 := by
  obtain ⟨eq,_,pu⟩ := spec hq hn
  exact budget hk hb (layers hq (window hk hq small).2.2 eq pu)

def program (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (q : ℕ) (go : Bool → S) (L : S → Cmd S) : Addr K S → Cmd (Addr K S) :=
  let j := block K q
  code e d q (base K q j) (gain K q j) (ctrl K S) (Watch.table (test e d) go L)

def entry (K q : ℕ) (S : Type) : Addr K S :=
  let j := block K q
  wire q (base K q j) (gain K q j) (ctrl K S) (.enter false (start (base K q j)))

theorem frame (go : Bool → S) {L : S → Cmd S} {a b u : Bits} {tree : Tree}
    (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (hq : q.Prime) (small : q ≤ 2^21)
    (ho : Odd n) (hn : 1<n)
    (r : Runs L (go (decide (rest n q<lead K n q))) u
      (stack (output e d (limbs n.size K) n X q) a) b tree) :
    Runs (program e d q go L) (entry K q S) u
      (stack (Frame.ready e d (limbs n.size K) n X) a) b (timed (price K n q) tree) := by
  obtain ⟨eq,nv,_⟩ := spec hq hn
  obtain ⟨he,_,_⟩ := decomposition hk hq small hn
  have fit : n < (2^K)^limbs n.size K := by have := fits hk hb;omega
  have pos := hq.pos
  have hl : 0 < lead K n q := pow_pos pos _
  have ht : 0 < lastPow K n q := pow_pos pos _
  have hv := (square hq hn).2.1
  have lo : rest n q < (2^K)^limbs n.size K :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hl ht)).trans_lt (by rw [← he];omega)
  have hi : lead K n q < (2^K)^limbs n.size K :=
    (Nat.le_mul_of_pos_right _ ht).trans_lt
      ((Nat.le_mul_of_pos_right _ hv).trans_lt (by rw [← he];omega))
  obtain ⟨hj,room,_⟩ := window hk hq small
  rw [price,timed_add]
  exact factor (ctrl K S) (Watch.table (test e d) go L) hq (even_two_mul _) hj room ho hn fit eq nv
    (step go lo hi r)

end BitRace.Frame.Factor.Half.Skewed
