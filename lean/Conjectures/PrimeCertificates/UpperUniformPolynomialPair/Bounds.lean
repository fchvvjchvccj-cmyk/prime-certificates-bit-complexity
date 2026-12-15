import Conjectures.PrimeCertificates.UpperUniformPolynomialPair.Algorithm

namespace UniformPair.Single

open Finset

variable {n r w : ℕ}

theorem distinct (h : Long n r w) (cop : r.Coprime n) :
    Function.Injective (fun i : Fin (w+1) => n^i.val % r) := by
  have aux (i j : Fin (w+1)) (lt : i.val < j.val) (he : n^i.val ≡ n^j.val [MOD r]) : False := by
    apply h (j.val-i.val-1) (by omega)
    apply Nat.ModEq.cancel_left_of_coprime (cop.pow_right i.val)
    rw [← pow_add, mul_one, show i.val+(j.val-i.val-1+1) = j.val by omega]
    exact he.symm
  intro i j he
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · exact (aux i j lt he).elim
  · exact Fin.ext eq
  · exact (aux j i gt he.symm).elim

theorem long_size (hr : 0 < r) (h : Long n r w) (cop : r.Coprime n) : w+1 ≤ r := by
  let f (i : Fin (w+1)) : Fin r := ⟨_,Nat.mod_lt (n^i.val) hr⟩
  have inj : Function.Injective f := fun _ _ he => distinct h cop (congrArg Fin.val he)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

def cap (b w : ℕ) := b*w*(w+1)+6

/-- 若所有模数都太早回到 1，最小公倍数便整除一个更小的正整数。 -/
theorem exists_long (hn : 2 ≤ n) (w : ℕ) :
    ∃ r, 1 ≤ r ∧ r ≤ cap n.size w ∧ Long n r w := by
  let d (i : ℕ) := n^(i+1)-1
  let s := ∑ i ∈ range w, (i+1)
  have eq : 2*s = (w+1)*w := by
    have h := sum_range_id_mul_two (w+1)
    rw [sum_range_succ', Nat.add_zero, Nat.add_sub_cancel] at h
    exact (mul_comm _ _).trans h
  have rad : cap n.size w = spanBound (n.size*s) := by
    unfold cap spanBound
    calc
      _ = n.size*((w+1)*w)+6 := by ring
      _ = _ := by rw [← eq]; ring
  have pos : 0 < ∏ i ∈ range w, d i := by
    apply prod_pos
    intro i _
    have : n ≤ n^(i+1) := Nat.le_self_pow (by omega) _
    unfold d
    omega
  have small : (∏ i ∈ range w, d i) ≤ 2^(n.size*s) := by
    rw [pow_mul, ← prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro i _
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (Nat.size_le.mp le_rfl).le _)
  by_contra! fail
  apply (large_lcm (n.size*s)).not_ge
  refine (Nat.le_of_dvd pos ?_).trans small
  rw [← rad]
  apply Finset.lcm_dvd
  intro r hr
  obtain ⟨lo,hi⟩ := mem_Icc.mp hr
  have bad := fail r lo hi
  unfold Long at bad
  push Not at bad
  obtain ⟨i,hi,he⟩ := bad
  apply dvd_trans _ (dvd_prod_of_mem d (mem_range.mpr hi))
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp he.symm

/-- 从 lo 起按升序找模数。扫描完仍未命中则返回右端点。 -/
def seek (n b : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | t+1, lo => if shared n lo b then lo else seek n b t (lo+1)

theorem seek_spec (n b t lo : ℕ) :
    lo ≤ seek n b t lo ∧ seek n b t lo ≤ lo+t ∧
    (seek n b t lo = lo+t ∨ Long n (seek n b t lo) (b^2)) ∧
    ∀ s, lo ≤ s → Long n s (b^2) → seek n b t lo ≤ s := by
  induction t generalizing lo with
  | zero => simp [seek]; exact fun _ h _ => h
  | succ t ih =>
    rw [seek]
    split
    · rename_i hit
      exact ⟨le_rfl, by omega, .inr ((shared_spec _ _ _).mp hit), fun _ h _ => h⟩
    · rename_i miss
      obtain ⟨hl,hu,he,minimal⟩ := ih (lo+1)
      refine ⟨by omega,by omega,he.imp (fun e => by omega) id,?_⟩
      intro s hs h
      have ne : s ≠ lo := fun e => miss ((shared_spec _ _ _).mpr (e ▸ h))
      exact minimal _ (by omega) h

def select (n : ℕ) :=
  let w := n.size^2
  seek n n.size (cap n.size w - (w+1)) (w+1)

theorem select_bounds (n : ℕ) :
    n.size^2+1 ≤ select n ∧ select n ≤ n.size^5+n.size^3+6 := by
  have h := seek_spec n n.size (cap n.size (n.size^2)-(n.size^2+1)) (n.size^2+1)
  have e : cap n.size (n.size^2) = n.size^5+n.size^3+6 := by unfold cap; ring
  have le : n.size^2 ≤ n.size^3 := by
    by_cases z : n.size = 0
    · simp [z]
    · exact Nat.pow_le_pow_right (by omega) (by decide)
  unfold select
  exact ⟨h.1, h.2.1.trans (by omega)⟩

theorem coprime_of_small (hr : 0 < r) (lt : r < n.minFac) : r.Coprime n := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  exact (lt.trans_le (Nat.minFac_le_of_dvd hp.two_le h2)).not_ge (Nat.le_of_dvd hr h1)

/-- 试除只需覆盖实际选中的模数。选择器即使在有小因子时返回端点也安全。 -/
theorem select_long (hn : 2 ≤ n) (big : select n < n.minFac) :
    Long n (select n) (n.size^2) := by
  let w := n.size^2
  obtain ⟨r,pos,le,h⟩ := exists_long hn w
  have lo : w+1 ≤ r := by
    by_contra! lt
    have small := lt.trans_le (select_bounds n).1
    exact lt.not_ge (long_size pos h (coprime_of_small pos (small.trans big)))
  obtain ⟨_,_,alt,minimal⟩ := seek_spec n n.size (cap n.size w-(w+1)) (w+1)
  rcases alt with eq|ok
  · have e : select n = r := le_antisymm (minimal _ lo h) (by
      change r ≤ seek n n.size (cap n.size w-(w+1)) (w+1)
      omega)
    rw [e]
    exact h
  · exact ok

end UniformPair.Single
