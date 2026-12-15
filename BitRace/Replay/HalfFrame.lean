import BitRace.Replay.HalfGate

/-! 从实际恢复帧出发。精确重数仅出现在后置条件和时钟中。
    两个分支收到不同的栈帧，均没有额外的随机输入。 -/

namespace BitRace.Frame.Factor.Half
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K N x n t X q j k v i z : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K} {S : Type} {D A : Digit K}


open Marked.MontGuard

def count (n q : ℕ) := (n-1).factorization q
def unitPart (n q : ℕ) := (n-1)/q^count n q
def root (n q : ℕ) := q^(count n q/2)
def rest (n q : ℕ) := q^(count n q%2)*unitPart n q
def top (K n q : ℕ) := q^(count n q%(2*span K (q^2)))*unitPart n q

theorem spec (hq : q.Prime) (hn : 1<n) :
    n-1=q^count n q*unitPart n q ∧ ¬q ∣ unitPart n q ∧ 0 < unitPart n q := by
  obtain ⟨k,v,eq,nv,pv,_⟩ := exists_factor hq hn
  have pos := hq.pos
  have he : count n q=k := by
    rw [count,eq,Nat.factorization_mul (by positivity) pv.ne',Finsupp.add_apply,
      Nat.factorization_pow_self hq,Nat.factorization_eq_zero_of_not_dvd nv,add_zero]
  have hu : unitPart n q=v := by
    rw [unitPart,he,eq,Nat.mul_div_cancel_left _ (by positivity)]
  rw [he,hu]
  exact ⟨eq,nv,pv⟩

theorem square (hq : q.Prime) (hn : 1<n) :
    n-1=(root n q)^2*rest n q ∧ 0<rest n q ∧ 0<root n q := by
  obtain ⟨eq,_,pu⟩ := spec hq hn
  have pos := hq.pos
  unfold root rest
  refine ⟨?_,by positivity,by positivity⟩
  rw [← mul_assoc,← pow_mul,← pow_add,
    show count n q/2*2+count n q%2=count n q by omega,← eq]

def output (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K) (N n X q : ℕ) :=
  nextFrame e d N (top K n q) (rest n q) n (root n q) X

def price (K n q : ℕ) :=
  bill K (limbs n.size K) (count n q/(2*span K (q^2))) +
    Sweep.cost (wide K) (limbs n.size K)

theorem bound (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (hq : q.Prime) (small : q ≤ 2^64)
    (hn : 1<n) : 512*(price K n q+8) ≤ n.size^2 := by
  obtain ⟨eq,_,pu⟩ := spec hq hn
  exact paid hk hb hq small eq pu

abbrev Addr (K : ℕ) (S : Type) := Place K ⊕ Sweep.PC Bool (wide K) ⊕ S

def ctrl (K : ℕ) (S : Type) : Sweep.PC Bool (wide K) ⊕ S := .inl (.enter false false)

def program (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (q : ℕ) (go : Bool → S) (L : S → Cmd S) : Addr K S → Cmd (Addr K S) :=
  let j := span K (q^2)
  code e d q (base K q j) (gain K q j) (ctrl K S) (Watch.table (test e d) go L)

def entry (K q : ℕ) (S : Type) : Addr K S :=
  let j := span K (q^2)
  wire q (base K q j) (gain K q j) (ctrl K S) (.enter false (start (base K q j)))

theorem frame (go : Bool → S) {L : S → Cmd S} {a b u : Bits} {tree : Tree}
    (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (hq : q.Prime) (small : q ≤ 2^64)
    (ho : Odd n) (hn : 1<n)
    (r : Runs L (go (decide (rest n q<root n q))) u
      (stack (output e d (limbs n.size K) n X q) a) b tree) :
    Runs (program e d q go L) (entry K q S) u
      (stack (Frame.ready e d (limbs n.size K) n X) a) b (timed (price K n q) tree) := by
  obtain ⟨eq,nv,_⟩ := spec hq hn
  obtain ⟨he,hv,ht⟩ := square hq hn
  have fit : n < (2^K)^limbs n.size K := by have := fits hk hb;omega
  have lo : rest n q < (2^K)^limbs n.size K :=
    (Nat.le_mul_of_pos_left _ (pow_pos ht 2)).trans_lt (by rw [← he];omega)
  have hi : root n q < (2^K)^limbs n.size K :=
    (Nat.le_self_pow (by decide : 2≠0) _).trans_lt
      ((Nat.le_mul_of_pos_right _ hv).trans_lt (by rw [← he];omega))
  obtain ⟨hj,room,_⟩ := window hk hq small
  rw [price,timed_add]
  exact factor (ctrl K S) (Watch.table (test e d) go L) hq hj room ho hn fit eq nv
    (step go lo hi r)

end BitRace.Frame.Factor.Half
