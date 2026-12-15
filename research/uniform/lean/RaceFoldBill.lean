import RaceFoldFuel

/-! 任意证书的拒绝燃料与实际成功路径上的条件性费用障碍。 -/
namespace BitRace.PlusTrace.Fold
open Replay BitRace.EF.Criterion.LucasSweep
open Solo (squares digits Split split_ok safe)

variable {n u v : ℕ}

theorem reject {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    (entry : e (active P.start) = 0) (spec : Uniform n (P.tree n))
    (c : Bits) (bad : ¬n.Prime ∨ c.length≠pick n ∨ Solo.accept n (Duo.read c+1)=false) :
    ∃ z ∈ (P.tree n).leaves, (P.tree n).time c ≤ (P.tree n).time z ∧
      ∀ fuel, run k (compile e P.K false) false n c fuel =
        if (P.tree n).time c+1 ≤ fuel then some (false,[]) else none := by
  obtain ⟨z,hz,ht⟩ := Tree.dominated (P.tree n) c
  refine ⟨z,hz,ht,fun fuel => ?_⟩
  have ha : (P.tree n).accept c=false := by
    apply Bool.eq_false_iff.mpr
    intro hy
    obtain ⟨hc,hh⟩ := (spec.accepts _).mp hy
    rcases bad with h|h|h
    · exact h (safe hh)
    · exact h hc
    · simp [h] at hh
  rw [P.ver_fuel e entry,ha]

theorem sequential {t : Tree} (h : Uniform n t) (hp : n.Prime) (hsplit : Split n u v)
    {K N : ℕ} (hk : 0<K) (hn : n.size ≤ K*N) (hs : K+288 ≤ 18*n.size)
    (paid : ∀ z ∈ t.good, total K N (squares u v) ≤ t.time z) :
    (∃ z ∈ t.good, CM.V n.size < t.time z + 1) ∧ ¬t.Pays n.size := by
  have ht := digits (split_ok hsplit)
  have ⟨hv,hu⟩ := Strip.Bill.limit hk hn ht hs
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

end BitRace.PlusTrace.Fold
