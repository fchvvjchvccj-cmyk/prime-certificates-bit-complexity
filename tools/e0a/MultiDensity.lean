import Mathlib

/-! 同一对非零底数可供所有目标素数使用。只对两个种子做笛卡尔积，不假设各阶事件独立。 -/
namespace BitRace.OrbitEnd.Multi
open Finset Polynomial

variable {n q k : ℕ} {Q : Finset ℕ}

def seeds (n : ℕ) := Ico 1 n
def misses (n q : ℕ) := (seeds n).filter fun (g : ℕ) => (g:ZMod n)^((n-1)/q)=1
def bad (n q : ℕ) := misses n q ×ˢ misses n q
def good (n : ℕ) (Q : Finset ℕ) := (seeds n ×ˢ seeds n) \ Q.biUnion (bad n)

theorem roots (hp : n.Prime) (dv : q ∣ n-1) : (misses n q).card ≤ (n-1)/q := by
  have : Fact n.Prime := ⟨hp⟩
  have pos : 0<(n-1)/q := Nat.div_pos (Nat.le_of_dvd (by have := hp.one_lt;omega) dv)
    (Nat.pos_of_dvd_of_pos dv (by have := hp.one_lt;omega))
  let P : (ZMod n)[X] := X^((n-1)/q) - C 1
  refine le_trans (b:=P.roots.toFinset.card) ?_ ?_
  · apply card_le_card_of_injOn (fun (g : ℕ) => (g:ZMod n))
    · intro g h
      have eq := (mem_filter.mp h).2
      rw [mem_coe,Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero pos 1)]
      change eval (g:ZMod n) P=0
      simp [P,eq]
    · intro a ha b hb eq
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt
        (mem_Ico.mp (mem_filter.mp ha).1).2 (mem_Ico.mp (mem_filter.mp hb).1).2
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_X_pow_sub_C _).le)

theorem square (hp : n.Prime) (dv : q ∣ n-1) : q^2*(bad n q).card ≤ (n-1)^2 := by
  rw [bad,card_product,←sq,←mul_pow]
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left q (roots hp dv)).trans
    (Nat.mul_div_le _ _)) _

theorem oddSum (hp : n.Prime) (hk : 2≤k)
    (ok : ∀ q ∈ Q, k≤q ∧ Odd q ∧ q ∣ n-1) :
    2*(k-1)*(∑ q ∈ Q, (bad n q).card) < (n-1)^2 := by
  induction Q using Finset.induction_on_min generalizing k with
  | empty =>
    have h : 0<n-1 := by have := hp.one_lt;omega
    simp only [sum_empty,mul_zero]
    positivity
  | insert q Q lt ih =>
    obtain ⟨l,odd,dv⟩ := ok q (mem_insert_self _ _)
    have tail := ih (k:=q+2) (by omega) (by
      intro r hr
      obtain ⟨_,o,d⟩ := ok r (mem_insert_of_mem hr)
      have := lt r hr
      have := Nat.odd_iff.mp o
      have := Nat.odd_iff.mp odd
      exact ⟨by omega,o,d⟩)
    rw [show q+2-1=q+1 by omega] at tail
    rw [sum_insert (fun m => (lt q m).false)]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (Nat.sub_le_sub_right l 1))) ?_
    have head := square hp dv
    generalize (bad n q).card = B at head ⊢
    generalize (∑ u ∈ Q, (bad n u).card) = T at tail ⊢
    generalize (n-1)^2 = R at *
    have h : (q-1)*(q+1) ≤ q^2 := by
      nlinarith [congrArg (fun t => t*(q+1)) (Nat.sub_add_cancel (by omega : 1≤q))]
    have a := (Nat.mul_le_mul_right B h).trans head
    have z := Nat.mul_lt_mul_of_pos_left tail (by omega : 0<q-1)
    apply Nat.lt_of_mul_lt_mul_left (a:=q+1)
    nlinarith only [a,z,congrArg (fun t => t*R) (Nat.sub_add_cancel (by omega : 1≤q))]

theorem majority (hp : n.Prime) (ok : ∀ q ∈ Q, Nat.Prime q ∧ q ∣ n-1) :
    (n-1)^2 < 2*(good n Q).card := by
  have odd := oddSum (Q:=Q.erase 2) hp (by decide : 2≤3) (by
    intro q m
    obtain ⟨ne,t⟩ := mem_erase.mp m
    obtain ⟨p,d⟩ := ok q t
    have := p.two_le
    exact ⟨by omega,p.odd_of_ne_two ne,d⟩)
  have h : 2*(∑ q ∈ Q, (bad n q).card) < (n-1)^2 := by
    by_cases b : 2 ∈ Q
    · rw [←sum_erase_add _ _ b]
      have := square hp (ok 2 b).2
      omega
    rw [erase_eq_of_notMem b] at odd
    omega
  have v := card_biUnion_le (s:=Q) (t:=bad n)
  have sub : Q.biUnion (bad n) ⊆ seeds n ×ˢ seeds n := by
    intro z hz
    obtain ⟨q,_,m⟩ := mem_biUnion.mp hz
    exact mem_product.mpr ⟨(mem_filter.mp (mem_product.mp m).1).1,
      (mem_filter.mp (mem_product.mp m).2).1⟩
  have count := card_sdiff_add_card_eq_card sub
  rw [card_product,←sq,show (seeds n).card=n-1 by simp [seeds]] at count
  unfold good
  omega

end BitRace.OrbitEnd.Multi
