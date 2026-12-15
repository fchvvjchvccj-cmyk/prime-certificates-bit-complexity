import BitRace.Speed

/-! An input-reading lower bound for *every* correct generator. It is not
enough to append bits to an accepted integer: the same random word must
still be a declared leaf on the new input. Kraft's inequality ensures this. -/

namespace BitRace.Replay

variable {k t : ℕ} {Q : Code k} {pc : Fin (k+1)} {x y a b o : Bits} {r : Bool × Bits}

private theorem longer_coin_word (h : loop Q true t pc x y a b o = some r)
    {d : Bits} (hd : d ≠ []) : loop Q true t pc x (y ++ d) a b o = none := by
  induction t generalizing pc x y a b o with
  | zero => contradiction
  | succ t ih =>
    obtain ⟨op, bit, jump, he⟩ : ∃ op bit jump, Q pc = (op, bit, jump) := ⟨_, _, _, rfl⟩
    rw [loop_step, he] at h ⊢
    fin_cases op
    · cases y with
      | nil => cases d with
        | nil => contradiction
        | cons => rfl
      | cons => contradiction
    · exact ih h
    · cases y with
      | nil => contradiction
      | cons => exact ih h
    all_goals exact ih h

theorem halting_prefix {n t u : ℕ} {z w : Bits} {v : Bool × Bits}
    (hz : run k Q true n z t = some r) (hw : run k Q true n w u = some v)
    (pre : z <+: w) : z = w := by
  obtain ⟨d, rfl⟩ := pre
  by_cases hd : d = []
  · simp [hd]
  have h := run_mono hz (le_max_left t u)
  have h' := run_mono hw (le_max_right t u)
  rw [run_eq_loop] at h h'
  rw [longer_coin_word h hd] at h'
  contradiction

/-- D fixes all halting coin words, even if the proposed leaf set depends on n. -/
theorem halting_mem {M : Machines} (hg : GeneratorCorrect M) {n : ℕ} {z : Bits}
    (hr : run M.k M.gen true n z t = some r) : z ∈ M.Z n := by
  by_contra missing
  have runs (w : Bits) (hw : w ∈ insert z (M.Z n)) :
      ∃ t v, run M.k M.gen true n w t = some v := by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨_, _, hr⟩
    · exact ⟨_, _, ((hg n).2.2.1 w hw).1⟩
  have pf : InformationTheory.IsPrefixFree (↑(insert z (M.Z n) : Finset Bits) : Set Bits) := by
    intro i hi j hj hij
    obtain ⟨_, _, h₁⟩ := runs i hi
    obtain ⟨_, _, h₂⟩ := runs j hj
    exact halting_prefix h₁ h₂ hij
  have hk : (insert z (M.Z n)).sum weight ≤ 1 := by
    have real := pf.finsetSum_one_div_card_pow_length_le_one
    simp only [Fintype.card_bool, Nat.cast_ofNat, div_pow, one_pow] at real
    rw [← Rat.cast_le (K := ℝ)]
    unfold weight
    push_cast
    exact real
  rw [Finset.sum_insert missing, (hg n).1] at hk
  linarith [EF.weight_pos z]

private theorem gen_reads (d : Bits) (h : loop Q true t pc x y a b o = some r) :
    ∃ i : ℕ, i + y.length + r.2.length + 1 ≤ t + o.length ∧
      (x.length < i ∨ loop Q true t pc (x ++ d) y a b o = some r) := by
  induction t generalizing pc x y a b o with
  | zero => contradiction
  | succ t ih =>
    obtain ⟨op, bit, jump, he⟩ : ∃ op bit jump, Q pc = (op, bit, jump) := ⟨_, _, _, rfl⟩
    rw [loop_step, he] at h
    simp only [loop_step, he]
    fin_cases op
    · cases y with
      | nil =>
        change some (bit, o.reverse) = some r at h
        cases Option.some.inj h
        exact ⟨0, by simp, .inr rfl⟩
      | cons => contradiction
    · obtain ⟨i, le, ext⟩ := ih h
      refine ⟨i + 1, by omega, ?_⟩
      cases x with
      | nil => exact .inl (by simp)
      | cons w xs =>
        rcases ext with ext | ext
        · exact .inl (by simpa using ext)
        · exact .inr ext
    · cases y with
      | nil => contradiction
      | cons =>
        obtain ⟨i, le, ext⟩ := ih h
        simp only [List.tail_cons, List.length_cons] at le ⊢
        exact ⟨i, by omega, ext⟩
    all_goals
      obtain ⟨i, le, ext⟩ := ih h
      simp only [List.length_cons] at *
      exact ⟨i, by omega, ext⟩

/-- A successful generator must read the full input and its end marker, use
all coins, write all certificate bits and execute the halt. -/
theorem gen_success_lower (P : EF.Candidate) {p : ℕ} {z : Bits} (hz : z ∈ P.M.ok p) :
    p.size + z.length + (P.M.out p z).2.length + 2 ≤ P.M.g p z := by
  have hp := prime_of_success P.generator P.verifier hz
  obtain ⟨mem, ok⟩ := Finset.mem_filter.mp hz
  have hr := ((P.generator p).2.2.1 z mem).1
  rw [run_eq_loop] at hr
  obtain ⟨i, le, ext⟩ := gen_reads p.bits hr
  have hi : p.bits.length < i := by
    refine ext.resolve_right (fun h => ?_)
    rw [← EF.bits_join] at h
    let m := p + 2 ^ p.size * p
    have hm : run P.M.k P.M.gen true m z (P.M.g p z) = some (P.M.out p z) := h
    have mem' := halting_mem P.generator hm
    have same := run_unique ((P.generator m).2.2.1 z mem').1 hm
    have hmp : m.Prime := prime_of_success P.generator P.verifier (z := z)
      (Finset.mem_filter.mpr ⟨mem', by rw [same]; exact ok⟩)
    have hd : p ∣ m := dvd_add (dvd_refl _) (dvd_mul_left _ _)
    have hpm : p < m := Nat.lt_add_of_pos_right (Nat.mul_pos (by positivity) hp.pos)
    exact (hmp.eq_one_or_self_of_dvd _ hd).elim hp.ne_one hpm.ne
  rw [Nat.size_eq_bits_len] at hi
  simp only [List.length_nil, Nat.add_zero] at le
  omega

end BitRace.Replay
