import BitRace.Handoff
import tools.e3.StripPath

/-! 交叉核验固定加性常数。后端的路径假设始终针对同一台程序。 -/
namespace BitRace.Replay.Composite.ShortWord

open BitRace.Replay.Composite.Dyadic BitRace.EF.Criterion
noncomputable section

variable {K k m : ℕ} [NeZero K] {A V : Type} [Fintype V] {W : Screen.Filter A}
  (B : Backend K W V) (e : Addr (Core K A V ⊕ OddPlan.Extra) ≃ Fin (k+1))

theorem slack_exact (hK : 13764 ≤ K) (C : ℕ) :
    Handoff.E3 ((plan B).plan.machine e) C ↔
      ∃ b₀ ≥ 2*K, ∀ n : ℕ, n%2 = 1 → b₀ ≤ n.size → ¬ n.Prime →
        blocked W n = false → hit n = false → ∀ z ∈ (B.tree n).leaves,
        setup K n + work K n + (B.tree n).ticks z + z.length + 3 ≤ CM.V n.size + C := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨max a (2*K+C),by omega,fun n ho hb hp hw hm z hz => ?_⟩
    have cap : CM.V n.size + C ≤ budget n.size := by
      have h₁ := (CM.V_le_U n.size).trans (CM.U_le_square (by omega))
      have h₂ : C ≤ n.size := by omega
      unfold budget
      nlinarith
    have hv (c : Bits) (hc : c.length ≤ budget n.size) :
        setup K n + 2 + (work K n + (B.tree n).time c) ≤ CM.V n.size + C := by
      have := h n hp (by omega) c hc
      rw [clock B e ho,hw,hm] at this
      exact this
    have ht := Tree.take_time hz (budget n.size)
    have hl := hv (z.take (budget n.size)) (by simp)
    rw [List.length_take] at ht
    have := hv z (by omega)
    rw [Tree.time_ticks hz] at this
    omega
  · rintro ⟨a,ha,h⟩
    refine ⟨a,fun n hp hb c _ => ?_⟩
    by_cases ho : n%2 = 1
    · by_cases he : (blocked W n || hit n) = true
      · exact ((caught B e ho hK (by omega) he c).2.le).trans (by omega)
      have ⟨hw,hm⟩ : blocked W n = false ∧ hit n = false := by simpa using he
      obtain ⟨z,hz,hc⟩ := (B.tree n).dominated c
      have := h n ho hb hp hw hm z hz
      rw [Tree.time_ticks hz] at hc
      rw [clock B e ho,hw,hm]
      simp only [Bool.false_eq_true,↓reduceIte]
      omega
    · have he := ((plan B).even_limit (n := n) (by omega)
        (fun eq => hp (eq.symm ▸ Nat.prime_two)) c).2
      change ((plan B).wrapped n).time c + 1 ≤ _
      have := short hK (ha.trans hb)
      unfold setup at this
      omega

def tape (n i : ℕ) : Bits := List.ofFn fun j : Fin (width n.size) => i.testBit j

/-- 若这个实际后端对相应短字执行完整的逐次满宽写回主幂，
    单是该字所走的路径便已经超过任何固定松弛量。 -/
theorem no_full_width [NeZero m] (B : Backend K (guard m) V)
    (e : Addr (Core K (Screen.Reg m × Sparse.Phase) V ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (start : ℕ)
    (path : ∀ n a i : ℕ, start ≤ n.size → n%2 = 1 → ¬ n.Prime →
      blocked (guard m) n = false → hit n = false →
      i < 2^width n.size → a = 1+i → (Binary.compute n a (n-1)).1 = 1 →
      orderOf (a : ZMod n) = 12 →
      n.size * (Binary.compute n a (n-1)).2 ≤ (B.tree n).time (tape n i))
    (C : ℕ) : ¬ Handoff.E3 ((plan B).plan.machine e) C := by
  rintro ⟨b,h⟩
  obtain ⟨n,a,i,hl,ho,hp,hb,hh,hc,hi,ha,hu,ht,_,hs⟩ := actual m (b+start+C+65)
  have hn : 1 < n := by omega
  have hcert : LargeOrder.Certified n (n-1).primeFactorsList :=
    ⟨Nat.prod_primeFactorsList (by omega), fun _ hq => ((Nat.mem_primeFactorsList (by omega : n-1 ≠ 0)).mp hq).1⟩
  have hv : orderOf (a : ZMod n) = 12 := by
    rw [Binary.value] at hu
    exact (stripped_order hcert hn hu).symm.trans (hs _ hcert).1
  have hcost := path n a i (by omega) ho hp hb hh hi ha hu hv
  have hsiz : (tape n i).length ≤ budget n.size := by
    rw [tape,List.length_ofFn]
    unfold width budget
    nlinarith [Nat.div_mul_le_self (3*n.size) 8]
  have he := h n hp (by omega) (tape n i) hsiz
  rw [clock B e ho,hb,hc,hh] at he
  simp only [Bool.false_eq_true,↓reduceIte] at he
  have hb' : 65 ≤ n.size := by omega
  have hv' := (CM.V_lt_U hb').trans (CM.U_lt_mul_pred hb')
  have hh' := Nat.mul_le_mul_left n.size ht
  have H := (Radix.bounds (by have := NeZero.pos K; omega : 0 < 2*K)
    (by omega : 0 < n.size)).2.1
  have h₁ : 28*n.size ≤ setup K n := by unfold setup Radix.height; omega
  rw [Nat.mul_sub,mul_one] at hv'
  rw [Nat.mul_add] at hh'
  omega

#print axioms slack_exact
#print axioms no_full_width

end
end BitRace.Replay.Composite.ShortWord
