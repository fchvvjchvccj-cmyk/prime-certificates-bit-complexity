import Conjectures.PrimeCertificates.FasterUniformBitRace.CMPath

/-! Exact difference between the two optimum CM bills. -/
namespace BitRace.CM

def gap (b : ℕ) := U b - V b

theorem U_eq_V_add_gap (b : ℕ) : U b = V b + gap b := by
  unfold gap
  have := V_le_U b
  omega

theorem gap_small {b : ℕ} (h : b ≤ 64) : gap b = 0 := by
  rw [gap, U_small h, V_small h]

theorem gap_step {b : ℕ} (h : 64 < b) : gap b = b + gap (q b) := by
  have hq : 1 ≤ q b := by unfold q; omega
  have e : b * q b = b * (q b - 1) + b := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
  have := V_le_U (q b)
  unfold gap
  rw [U_step h, V_step h, e]
  omega

def terminal (b : ℕ) := ((b :: canonicalPath b).getLast?.getD b)
def paritySum (b : ℕ) := ((edges b (canonicalPath b)).map (fun e => e.1 % 2)).sum

/-- Telescoping including the exact parity correction. -/
theorem gap_identity (b : ℕ) :
    gap b = ((edges b (canonicalPath b)).map Prod.fst).sum ∧
    gap b + 2 * terminal b + paritySum b = 2 * b + 4 * (canonicalPath b).length ∧
    paritySum b ≤ (canonicalPath b).length ∧
    (canonicalPath b).length ≤ (b - 4).size := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h : 64 < b
    · obtain ⟨sum, eq, par, ht⟩ := ih (q b) (q_lt h)
      have step : canonicalPath b = q b :: canonicalPath (q b) := by
        rw [canonicalPath, dite_eq_left h]
      have tail : terminal b = terminal (q b) := by
        simp [terminal, step, List.getLast?_eq_getLast_of_ne_nil]
      have ed : edges b (canonicalPath b) = (b, q b) :: edges (q b) (canonicalPath (q b)) := by
        rw [step]; rfl
      have odd : paritySum b = b % 2 + paritySum (q b) := by
        simp only [paritySum, ed, List.map_cons, List.sum_cons]
      have dec : (q b - 4).size < (b - 4).size := by
        have p : 0 < (b - 4).size := Nat.size_pos.mpr (by omega)
        rw [show q b - 4 = (b - 4).div2 by rw [Nat.div2_val]; unfold q; omega,
            ← Nat.size_eq_bits_len, Nat.div2_bits_eq_tail, List.length_tail, Nat.size_eq_bits_len]
        omega
      have qeq : 2 * q b + b % 2 = b + 4 := by unfold q; omega
      rw [gap_step h, tail, odd, ed, step, List.length_cons]
      simp only [List.map_cons, List.sum_cons]
      omega
    · have empty : canonicalPath b = [] := by rw [canonicalPath, dite_eq_right h]
      simp [gap_small (le_of_not_gt h), terminal, paritySum, edges, empty]

/-- An explicit logarithmic error bound. For b ≥ 65 the lower constant 125
already works on the first step and is sharp at b = 125. -/
theorem gap_bounds {b : ℕ} (hb : 65 ≤ b) :
    2 * b ≤ gap b + 125 ∧ gap b ≤ 2 * b + 4 * (b - 4).size := by
  obtain ⟨_, eq, odd, depth⟩ := gap_identity b
  have last : terminal b ≤ 64 := (path_canonical b).1
  have nonempty : 0 < (canonicalPath b).length := by
    rw [canonicalPath, dite_eq_left (show 64 < b from hb), List.length_cons]
    omega
  omega

/-- A concrete check of the strict retry boundary. -/
theorem costs_2048 : U 2048 = 2808074 ∧ V 2048 = 2804028 ∧ gap 2048 = 4046 := by
  have hu : U 2048 = 2808074 := by
    rw [U_step (by decide : 64 < 2048), U_step (by decide : 64 < q 2048)]
    change 2048 * 1026 + (1026 * 515 + U 515) = _
    rw [U_step (by decide : 64 < 515), U_step (by decide : 64 < q 515)]
    change 2048 * 1026 + (1026 * 515 + (515 * 259 + (259 * 131 + U 131))) = _
    rw [U_step (by decide : 64 < 131), U_step (by decide : 64 < q 131),
        U_small (by decide : q (q 131) ≤ 64)]
    norm_num [q]
  have hv : V 2048 = 2804028 := by
    rw [V_step (by decide : 64 < 2048), V_step (by decide : 64 < q 2048)]
    change 2048 * 1025 + (1026 * 514 + V 515) = _
    rw [V_step (by decide : 64 < 515), V_step (by decide : 64 < q 515)]
    change 2048 * 1025 + (1026 * 514 + (515 * 258 + (259 * 130 + V 131))) = _
    rw [V_step (by decide : 64 < 131), V_step (by decide : 64 < q 131),
        V_small (by decide : q (q 131) ≤ 64)]
    norm_num [q]
  exact ⟨hu, hv, by rw [gap, hu, hv]⟩

end BitRace.CM
