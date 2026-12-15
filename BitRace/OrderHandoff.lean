import BitRace.OrderTeam

/-! Integration with the E0a/E3 team's actual verifier split. -/
namespace BitRace.OrderSample

open Replay Handoff

/-- The original E-team job, with no length restriction on rejected strings,
is strong enough for the budgeted weak form with zero extra steps. -/
theorem from_partner_E2 (P : EF.Candidate) (he : EF.PrimeRejectJob P) : E2 P.M 0 := by
  obtain ⟨i, h⟩ := he
  exact ⟨i, fun p hp hs c _ bad => (h p.size hs p c rfl ⟨hp, bad⟩).le⟩

theorem from_partner_E3 (P : EF.Candidate) (he : EF.NonprimeJob P) : E3 P.M 0 := by
  obtain ⟨i, h⟩ := he
  exact ⟨i, fun n hn hs c _ => (h n.size hs n c rfl hn).le⟩

theorem E23_partner {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    (entry : e (active P.start) = 0) (valid : Valid P.tree) :
    let C := P.candidate e entry valid
    EF.VerifierJob C ↔ EF.PrimeRejectJob C ∧ EF.NonprimeJob C := by
  dsimp only
  constructor
  · intro h
    exact (EF.verifierJob_iff_cases _).mp h |>.2
  · rintro ⟨⟨a, hp⟩, ⟨b, hn⟩⟩
    exact (verifier_iff_all_E23 P e entry valid).mpr
      ⟨⟨a, fun n hs p pr size c bad => hp n hs p c size ⟨pr, bad⟩⟩,
       ⟨b, fun n hs x np size c => hn n hs x c size np⟩⟩

theorem E2_shortcut {S : Type} {k : ℕ} (P : Plan S) (e : Addr S ≃ Fin (k+1))
    (entry : e (active P.start) = 0) (valid : Valid P.tree)
    (he : EF.PrimeRejectJob (P.candidate e entry valid)) :
    EF.AcceptedJob (P.candidate e entry valid) := by
  obtain ⟨i, h⟩ := he
  refine ⟨i, fun b hb n c hs ha => ?_⟩
  obtain ⟨hp, ok⟩ := ha
  change (P.tree n).accept c = true at ok
  have leaf := Tree.accepted_leaf ok
  obtain ⟨time, reject⟩ := Tree.extend_leaf leaf [false]
  have ht : (P.tree n).time (c ++ [false]) + 1 < CM.V b :=
    h b hb n (c ++ [false]) hs ⟨hp, by
      change (P.tree n).accept (c ++ [false]) = false
      simp [reject]⟩
  rw [time] at ht
  exact ht

private theorem V_large {b : ℕ} (h : 65 ≤ b) : 5 ≤ CM.V b := by
  have s : CM.V 65 = 2145 := by
    rw [CM.V_step (by decide : 64 < 65), CM.V_small (by decide : CM.q 65 ≤ 64)]
    norm_num [CM.q]
  exact (show 5 ≤ CM.V 65 by omega).trans (CM.V_mono h)

/-- Direct handoff: E2 and E3 have separate constants. No pre-existing
prime completeness for large inputs is needed. The alternative route for
uncovered primes is explicit. The selector and q acquisition are not free. -/
theorem frozen {S : Type} [Fintype S] (P : OddPlan S) {a c m : ℕ} (hm : 256 + 2*a ≤ m)
    (safe : ∀ n : ℕ, n % 2 = 1 → ∀ z, (P.tree n).accept z = true →
      n.Prime ∧ 0 < z.length ∧ (n.size < m → z.length ≤ budget n.size))
    (small : ∀ p : ℕ, p % 2 = 1 → p.size < m → p.Prime → ∃ z, (P.tree p).accept z = true)
    (e2 : ∀ p : ℕ, p.Prime → m ≤ p.size → p % 2 = 1 →
      ∀ w : Bits, w.length ≤ budget p.size → (P.tree p).accept w = false →
        (P.tree p).time w + 2 ≤ CM.V p.size + a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → m ≤ n.size → n % 2 = 1 →
      ∀ w : Bits, w.length ≤ budget n.size → (P.tree n).time w + 2 ≤ CM.V n.size + c)
    (route : ∀ p : ℕ, p.Prime → m ≤ p.size → p % 2 = 1 →
      Covered (P.tree p) p ∨ 1 < Tree.credit (CM.U p.size) (P.tree p)) :
    D3.Frozen := by
  have f := odd_F P hm e2 route
  have valid : Valid P.wrapped := by
    apply P.valid
    · intro p odd hp
      by_cases h : p.size < m
      · exact small p odd h hp
      have pays := f _ (le_of_not_gt h) p hp rfl
      rw [Tree.pays_iff_credit, OddPlan.wrapped, ite_eq_left odd, Tree.credit] at pays
      exact Tree.success_of_credit (by linarith : 0 < Tree.credit (CM.U p.size) (P.tree p))
    · intro n ho z hz
      obtain ⟨hp, pos, length⟩ := safe n ho z hz
      refine ⟨hp, pos, ?_⟩
      by_cases h : n.size < m
      · exact length h
      have cap : CM.V n.size + a ≤ budget n.size := by
        have h₁ := (CM.V_le_U n.size).trans (CM.U_le_square (by omega))
        have h₂ : a ≤ n.size := by omega
        unfold budget
        nlinarith
      by_contra! long
      let w := z.take (budget n.size)
      have len : w.length = budget n.size := by
        simp [w, List.length_take, long.le]
      have ne : w ≠ z := fun eq => by rw [eq] at len; omega
      have bad := (Tree.truncated (Tree.accepted_leaf hz) (List.take_prefix _ z) ne).2
      have fast := e2 n hp (by omega) ho w len.le bad
      have cost : w.length < (P.tree n).time w := Tree.take_time (Tree.accepted_leaf hz) _
      omega
  obtain ⟨k, e, start⟩ := addresses P.plan.start
  let C := P.plan.candidate e start valid
  have he2 : E2 C.M a := by
    refine ⟨m, fun p hp hs w hw bad => ?_⟩
    have odd := hp.eq_two_or_odd.resolve_left (by
      intro eq
      have h₂ : Nat.size 2 ≤ 2 := Nat.size_le.mpr (by decide)
      rw [← eq] at h₂
      omega)
    change (P.wrapped p).accept w = false at bad
    change (P.wrapped p).time w + 1 ≤ _
    rw [OddPlan.wrapped, ite_eq_left odd] at bad ⊢
    exact e2 p hp hs odd w hw bad
  have he3 : E3 C.M c := by
    refine ⟨m, fun n hn hs w hw => ?_⟩
    change (P.wrapped n).time w + 1 ≤ _
    by_cases odd : n % 2 = 1
    · rw [OddPlan.wrapped, ite_eq_left odd]
      exact e3 n hn hs odd w hw
    have ne : n ≠ 2 := fun eq => hn (eq.symm ▸ Nat.prime_two)
    exact ((P.even_limit (by omega : n % 2 = 0) ne w).2.trans
      (V_large (by omega : 65 ≤ n.size))).trans (Nat.le_add_right _ _)
  have hf : EF.GeneratorJob C :=
    ⟨m, fun b hb => (P.plan.generator_iff e start valid b).mpr (f b hb)⟩
  apply Handoff.frozen_of_E2_E3_F C (T := P.wrapped) (c := 0)
    (fun _ _ => ⟨rfl,rfl⟩) he2 he3
  obtain ⟨j, h⟩ := hf
  refine ⟨j, fun p hp hs => ?_⟩
  simpa using ((Integration.generatorBound_iff C.M p.size).mp
    ((EF.generateAt_iff C p.size).mp (h _ hs)) p hp rfl).le

end BitRace.OrderSample
