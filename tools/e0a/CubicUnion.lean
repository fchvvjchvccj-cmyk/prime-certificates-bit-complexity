import CubicCover

/-! 证书按有限函数计数。允许各候选通过事件重合。 -/
namespace BitRace.Triad
open Finset

theorem unionCount {b k : ℕ} (candidates : Finset ℕ) (pass : ℕ → Finset ℕ)
    (M : ℕ) (hm : 0<M) (hb : 64≤b)
    (sq : candidates.card^2 ≤ 2^b) (steps : b+12≤3*k)
    (rate : ∀ d ∈ candidates, 55*b*(pass d).card ≤ 19*(b+1)*M) :
    64*((candidates.biUnion (fun d => Fintype.piFinset (fun _ : Fin k => pass d))).card) <
      M^k := by
  classical
  let events := fun d => Fintype.piFinset (fun _ : Fin k => pass d)
  let r : ℚ := 247/704
  have up (d : ℕ) (hd : d ∈ candidates) : ((events d).card : ℚ) ≤ (r*M)^k := by
    have e := (div_le_iff₀ (by positivity : (0:ℚ)<M)).mp (oneWord hb hm (rate d hd))
    simp only [events,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) e _
  have h : ((candidates.biUnion events).card:ℚ) ≤ candidates.card*(r*M)^k := by
    have c : (candidates.biUnion events).card ≤ ∑ d ∈ candidates, (events d).card :=
      card_biUnion_le
    have t : ((candidates.biUnion events).card:ℚ) ≤ ∑ d ∈ candidates, ((events d).card:ℚ) := by
      exact_mod_cast c
    simpa using t.trans (sum_le_sum up)
  have u := risk (D:=(candidates.card:ℚ)) (by exact_mod_cast sq) steps
  have a := mul_lt_mul_of_pos_right u (show (0:ℚ)<M^k by positivity)
  rw [mul_pow,← mul_assoc] at h
  have g : (64:ℚ)*(candidates.biUnion events).card < (M:ℚ)^k := by linarith
  exact_mod_cast g

theorem clockMargins {x : ℚ} :
    (1/3+x < 61/64*(2/3) ↔ x < 29/96) ∧
    (1/3+x < 63/64*(2/3) ↔ x < 31/96) ∧ (1/6+x < 2/3 ↔ x < 1/2) := by
  constructor
  · constructor <;> intro h <;> linarith
  constructor <;> constructor <;> intro h <;> linarith

end BitRace.Triad
