import RaceCoverFast

/-! 总幂按两个二进制指数段逐次平方时，已足以在成功叶上超时。 -/
namespace BitRace.PlusTrace.Cover
open Replay BitRace.EF.Criterion.LucasSweep
variable {n r : ℕ} {l : List ℕ}

def squares (n : ℕ) := ((parts n).1.size-1)+((parts n).2.prod.size-1)

theorem digits (hn : 1<n) (h : Part n r l) : n.size ≤ (r.size-1)+(l.prod.size-1)+4 := by
  have he : n-1 < 2^(r.size+l.prod.size) := by
    rw [h.split,pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
  have hh : n < 2^(r.size+l.prod.size+1) := by rw [pow_succ];omega
  have := Nat.size_le.mpr hh
  omega

theorem Uniform.reachable {p : ℕ} {t : Tree} (h : Uniform p t) (hp : p.Prime) :
    ∃ z ∈ t.good, z.length=Duo.width p := by
  obtain ⟨a,ha,he⟩ := complete hp
  obtain ⟨z,hz,hr⟩ := Duo.encode ha
  exact ⟨z,Finset.mem_filter.mpr ⟨(h.len _).mpr hz,(h.accepts _).mpr ⟨hz,by rw [hr,he]⟩⟩,hz⟩

theorem sequential {t : Tree} (h : Uniform n t) (hp : n.Prime) (hb : 36 ≤ n.size)
    {K N : ℕ} (hk : 0<K) (hn : n.size ≤ K*N) (hs : K+288 ≤ 18*n.size)
    (paid : ∀ z ∈ t.good, total K N (squares n) ≤ t.time z) :
    (∃ z ∈ t.good, CM.V n.size < t.time z + 1) ∧ ¬t.Pays n.size := by
  have ht := digits hp.one_lt (parts_spec hb).1
  have ⟨hv,hu⟩ := EuclidStrip.Bill.limit hk hn ht hs
  obtain ⟨z,hz,_⟩ := h.reachable hp
  refine ⟨⟨z,hz,Nat.lt_succ_of_le (hv.le.trans (paid z hz))⟩,?_⟩
  rw [h.cancel,not_lt]
  calc
    _ = ∑ _ ∈ t.good, CM.U n.size := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ w ∈ t.good, t.cost w := Finset.sum_le_sum fun w hw =>
      hu.le.trans ((paid w hw).trans (Nat.le_add_right _ _))
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem primes {S : Type} (P : Plan S) (spec : ∀ n, Uniform n (P.tree n))
    (K : ℕ) (hk : 0<K) (N : ℕ → ℕ) (hn : ∀ n : ℕ, n.size ≤ K*N n)
    (paid : ∀ n : ℕ, n.Prime → 36 ≤ n.size → ∀ z ∈ (P.tree n).good,
      total K (N n) (squares n) ≤ (P.tree n).time z) (L : ℕ) :
    ∃ n : ℕ, n.Prime ∧ L<n.size ∧
      (∃ z ∈ (P.tree n).good, CM.V n.size < (P.tree n).time z+1) ∧
      ¬(P.tree n).Pays n.size := by
  obtain ⟨n,hl,hp⟩ := Nat.exists_infinite_primes (2^(L+K+36))
  have := Nat.lt_size.mpr hl
  exact ⟨n,hp,by omega,sequential (spec n) hp (by omega) hk (hn n) (by omega)
    (paid n hp (by omega))⟩

end BitRace.PlusTrace.Cover
