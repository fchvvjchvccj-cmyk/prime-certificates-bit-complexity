import Conjectures.PrimeCertificates.FasterUniformBitRace.FirstHalt
import BitRace.Correctness

/-! Necessary I/O costs for the two jobs, independent of the primality algorithm. -/
namespace BitRace.EF

variable {k t : ℕ} {P : Code k} {pc : Fin (k + 1)} {x y a b o : Bits} {r : Bool × Bits}

/-- The bits are read least significant first, so concatenation shifts the suffix. -/
theorem bits_join (n m : ℕ) :
    (n + 2 ^ n.size * m).bits = n.bits ++ m.bits := by
  induction n using Nat.binaryRec' with
  | zero => simp [Nat.size_zero]
  | bit w n hw ih =>
    have hn : Nat.bit w n ≠ 0 := by simpa [Nat.bit_eq_zero_iff] using hw
    have he : Nat.bit w n + 2 ^ (n.size + 1) * m = Nat.bit w (n + 2 ^ n.size * m) := by
      rw [Nat.bit_add', pow_succ]
      simp [Nat.bit]
      ring
    rw [Nat.size_bit hn, Nat.bits_append_bit _ _ hw, he,
      Nat.bits_append_bit _ _ (fun h => hw (by omega)), ih]
    rfl

/-- Count reads of each tape separately. Unless its end marker has been read,
appending an arbitrary fixed suffix to that tape preserves this run. -/
private theorem reads_or_extend (dx dy : Bits)
    (h : loop P false t pc x y a b o = some r) :
    ∃ i j : ℕ, i + j + 1 ≤ t ∧
      (x.length < i ∨ loop P false t pc (x ++ dx) y a b o = some r) ∧
      (y.length < j ∨ loop P false t pc x (y ++ dy) a b o = some r) := by
  induction t generalizing pc x y a b o with
  | zero => contradiction
  | succ t ih =>
    obtain ⟨op, bit, jump, he⟩ : ∃ op bit jump, P pc = (op, bit, jump) := ⟨_, _, _, rfl⟩
    simp only [loop_step, he] at h ⊢
    fin_cases op
    · exact ⟨0, 0, by omega, .inr h, .inr h⟩
    · obtain ⟨i, j, ht, hx, hy⟩ := ih h
      refine ⟨i + 1, j, by omega, ?_, hy⟩
      cases x with
      | nil => exact .inl (by simp)
      | cons w xs =>
        rcases hx with hx | hx
        · exact .inl (by simpa using hx)
        · exact .inr hx
    · obtain ⟨i, j, ht, hx, hy⟩ := ih h
      refine ⟨i, j + 1, by omega, hx, ?_⟩
      cases y with
      | nil => exact .inl (by simp)
      | cons w ys =>
        rcases hy with hy | hy
        · exact .inl (by simpa using hy)
        · exact .inr hy
    all_goals
      obtain ⟨i, j, ht, hx, hy⟩ := ih h
      exact ⟨i, j, by omega, hx, hy⟩

/-- 若停机前的指令数不超过已有证书的长度，就不可能探测到证书末尾。
    这里必须用核验模式，制证模式还会在停机时检查随机带是否耗尽。 -/
theorem run_append_of_short {n : ℕ} {c : Bits} (d : Bits)
    (h : run k P false n c t = some r) (ht : t ≤ c.length + 1) :
    run k P false n (c ++ d) t = some r := by
  rw [run_eq_loop] at h ⊢
  obtain ⟨i, j, hij, _, hy⟩ := reads_or_extend [] d h
  exact hy.resolve_left (by omega)

/-- E must pay for both complete tapes, both end markers, and a halt.
Appending a copy of the integer gives a composite. Extending the certificate
beyond the budget must also change an accepting run. -/
theorem accepted_read_cost {M : Machines} (hv : VerifierCorrect M) {n : ℕ} {c : Bits}
    (ha : (M.ans n c).1 = true) : n.size + c.length + 3 ≤ M.v n c := by
  have hp := ((hv n c).2.2 ha).1
  have hr := (hv n c).1
  rw [run_eq_loop] at hr
  let suffix := List.replicate (budget n.size + 1) false
  obtain ⟨i, j, ht, hi, hj⟩ := reads_or_extend n.bits suffix hr
  have hx : n.bits.length < i := by
    refine hi.resolve_right (fun h => ?_)
    rw [← bits_join] at h
    let m := n + 2 ^ n.size * n
    have he : M.ans m c = M.ans n c := run_unique (hv m c).1 h
    have hmp := ((hv m c).2.2 (he.symm ▸ ha)).1
    have hd : n ∣ m := dvd_add (dvd_refl _) (dvd_mul_left _ _)
    have hnm : n < m := Nat.lt_add_of_pos_right (Nat.mul_pos (by positivity) hp.pos)
    exact (hmp.eq_one_or_self_of_dvd _ hd).elim hp.ne_one hnm.ne
  have hy : c.length < j := by
    refine hj.resolve_right (fun h => ?_)
    have he : M.ans n (c ++ suffix) = M.ans n c := run_unique (hv n (c ++ suffix)).1 h
    have hl := ((hv n (c ++ suffix)).2.2 (by rw [he]; exact ha)).2.2
    simp [suffix] at hl
    omega
  rw [Nat.size_eq_bits_len] at hx
  omega

/-- Every returning generator leaf consumes its full coin word and pays for
each written output bit, even when the success bit is false. -/
private theorem leaf_io {t : ℕ} (h : loop P true t pc x y a b o = some r) :
    y.length + r.2.length + 1 ≤ t + o.length := by
  induction t generalizing pc x y a b o with
  | zero => contradiction
  | succ t ih =>
    obtain ⟨op, bit, jump, he⟩ : ∃ op bit jump, P pc = (op, bit, jump) := ⟨_, _, _, rfl⟩
    rw [loop_step, he] at h
    fin_cases op
    · cases y with
      | nil =>
        change some (bit, o.reverse) = some r at h
        cases Option.some.inj h
        simp
      | cons => contradiction
    · have := ih h
      omega
    · cases y with
      | nil => contradiction
      | cons w ys =>
        have := ih h
        simp only [List.tail_cons, List.length_cons] at this ⊢
        omega
    all_goals
      have := ih h
      simp only [List.length_cons] at *
      omega

theorem generator_io_cost {M : Machines} (hg : GeneratorCorrect M) {n : ℕ} {z : Bits}
    (hz : z ∈ M.Z n) : z.length + (M.out n z).2.length + 1 ≤ M.g n z := by
  have h := ((hg n).2.2.1 z hz).1
  rw [run_eq_loop] at h
  simpa using leaf_io h

end BitRace.EF
