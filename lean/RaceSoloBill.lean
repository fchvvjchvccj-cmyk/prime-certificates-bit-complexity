import RaceSoloBox

/-! 缩短随机字不会自动缩短两段总幂。以实际采用的两个相乘指数为参数。 -/
namespace BitRace.PlusTrace.Solo
open Replay BitRace.EF.Criterion.LucasSweep
variable {n u v : ℕ}

def squares (u v : ℕ) := (u.size-1)+(v.size-1)

theorem digits (h : n-1=u*v) : n.size ≤ squares u v+4 := by
  have he : n-1 < 2^(u.size+v.size) := by
    rw [h,pow_add];exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
  have hh : n < 2^(u.size+v.size+1) := by rw [pow_succ];omega
  have := Nat.size_le.mpr hh
  unfold squares;omega

/-- 若使用单因子试验就取 E,Q，回退则见证第九轮实际选择的部分分解。 -/
def Split (n u v : ℕ) : Prop :=
  match select n with
  | some c => u=c.E ∧ v=c.Q
  | none => ∃ l, Cover.Part n u l ∧ v=l.prod ∧ ∀ a, Cover.auto n a=Cover.check n u l a

theorem split_ok (h : Split n u v) : n-1=u*v := by
  unfold Split at h
  split at h
  next c he =>
    obtain ⟨rfl,rfl⟩ := h
    exact (selected he).2.1.split
  · obtain ⟨l,hl,rfl,_⟩ := h
    exact hl.split

theorem split_exists (hp : n.Prime) (hb : 36≤n.size) : ∃ u v, Split n u v := by
  unfold Split
  cases select n with
  | some c => exact ⟨c.E,c.Q,rfl,rfl⟩
  | none =>
    obtain ⟨r,l,hl,_,he⟩ := Cover.selection n hp hb
    exact ⟨r,l.prod,l,hl,rfl,he⟩

theorem sequential {t : Tree} (h : Uniform n t) (hp : n.Prime) (hsplit : Split n u v)
    {K N : ℕ} (hk : 0<K) (hn : n.size ≤ K*N) (hs : K+288 ≤ 18*n.size)
    (paid : ∀ z ∈ t.good, total K N (squares u v) ≤ t.time z) :
    (∃ z ∈ t.good, CM.V n.size < t.time z + 1) ∧ ¬t.Pays n.size := by
  have ht := digits (split_ok hsplit)
  have ⟨hv,hu⟩ := EuclidStrip.Bill.limit hk hn ht hs
  obtain ⟨z,hz,_⟩ := h.reach hp
  refine ⟨⟨z,hz,Nat.lt_succ_of_le (hv.le.trans (paid z hz))⟩,?_⟩
  rw [h.cancel,not_lt]
  calc
    _ = ∑ _ ∈ t.good, CM.U n.size := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ w ∈ t.good, t.cost w := Finset.sum_le_sum fun w hw =>
      hu.le.trans ((paid w hw).trans (Nat.le_add_right _ _))
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)


theorem primes {S : Type} (P : Plan S) (spec : ∀ n, Uniform n (P.tree n))
    (K : ℕ) (hk : 0<K) (N : ℕ → ℕ) (hn : ∀ n : ℕ, n.size ≤ K*N n)
    (paid : ∀ n : ℕ, n.Prime → 36 ≤ n.size → ∃ u v, Split n u v ∧
      ∀ z ∈ (P.tree n).good, total K (N n) (squares u v) ≤ (P.tree n).time z) (L : ℕ) :
    ∃ n : ℕ, n.Prime ∧ L<n.size ∧
      (∃ z ∈ (P.tree n).good, CM.V n.size < (P.tree n).time z+1) ∧
      ¬(P.tree n).Pays n.size := by
  obtain ⟨n,hl,hp⟩ := Nat.exists_infinite_primes (2^(L+K+36))
  have := Nat.lt_size.mpr hl
  obtain ⟨u,v,hs,hc⟩ := paid n hp (by omega)
  exact ⟨n,hp,by omega,sequential (spec n) hp hs hk (hn n) (by omega) hc⟩

end BitRace.PlusTrace.Solo
