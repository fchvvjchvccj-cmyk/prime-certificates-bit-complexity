import tools.e3.DeepFamily

/-! 比较两个候选的同次幂。共同缩放因子会消去，无需猜测蒙哥马利基数的余数。 -/
namespace BitRace.Replay.Composite.DeepHalf

open LiveReuse BitRace.Marked.MontGuard
variable {n p m v t c i x k b M : ℕ}

private theorem one_iff : x^k ≡ 1 [MOD p] ↔ orderOf (x:ZMod p) ∣ k := by
  rw [orderOf_dvd_iff_pow_eq_one,← Nat.cast_pow,← Nat.cast_one (R:=ZMod p),
    ZMod.natCast_eq_natCast_iff]

theorem Trap.reduce (h : Trap n p m) (hx : x.Coprime n)
    (no : ¬ x^(12*m) ≡ 1 [MOD p]) :
    (¬ x^12 ≡ 1 [MOD n]) ∧ (¬ x^(n-1) ≡ 1 [MOD p]) ∧
    SingleLate.Miss n x := by
  have ord := one_iff.mp (Nat.ModEq.pow_card_sub_one_eq_one h.prime
    (Nat.Coprime.of_dvd_right h.dv hx))
  have fail : ¬ x^(2*(n-1)) ≡ 1 [MOD p] := by
    intro eq
    have dv := ((h.exp.mul_left 2).dvd_iff ord).mp (one_iff.mp eq)
    exact no (one_iff.mpr (dv.trans (Nat.mul_dvd_mul_right (by decide : 2 ∣ 12) m)))
  refine ⟨fun e => no (one_iff.mpr ((one_iff.mp (e.of_dvd h.dv)).trans (dvd_mul_right _ _))),
    fun e => fail (one_iff.mpr ((one_iff.mp e).trans (dvd_mul_left _ _))),SingleLate.miss ?_⟩
  rw [Ne,← Nat.cast_pow,← Nat.cast_one (R:=ZMod n),ZMod.natCast_eq_natCast_iff]
  exact fun e => fail (e.of_dvd h.dv)

theorem Trap.choose (h : Trap n p m) (w : Pair n i) :
    ∃ c, (c=w.c ∨ c=w.c+64) ∧ ¬ (c*w.y)^(12*m) ≡ (radix n)^(12*m) [MOD p] := by
  by_contra! all
  have eq := (all w.c (.inl rfl)).trans (all (w.c+64) (.inr rfl)).symm
  rw [mul_pow,mul_pow] at eq
  have cp := (Nat.Coprime.of_dvd_right h.dv w.cop).pow_left (12*m)
  have cut := Nat.ModEq.cancel_right_of_coprime cp.symm.gcd_eq_one eq
  have right := (Nat.pow_le_pow_left w.hi (12*m)).trans_lt h.huge
  have hm := h.pos
  have left : w.c^(12*m) < (w.c+64)^(12*m) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  exact left.ne (cut.eq_of_lt_of_lt (left.trans right) right)

structure Late (M n i : ℕ) (z : Bits) : Prop where
  bad : Bad M n z
  raw : (Marked.base z).Coprime n
  unit : (value n z).Coprime n
  gate : Marked.base z%64/8 = i
  miss : SingleLate.Miss n (value n z)

theorem Trap.live (h : Trap n p m) (hm : 131072 ≤ M) (hb : M ≤ n.size) (hi : i < 8) :
    ∃ z, Late M n i z := by
  obtain ⟨w⟩ := pair h.big h.three hi
  obtain ⟨c,hc,avoid⟩ := h.choose w
  obtain ⟨z,hz,eq,gate⟩ := w.words c hc
  have cr : (radix n).Coprime n := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr h.odd
  have ha : Marked.base z ≡ value n z*radix n [MOD n] := represented h.odd.pos cr
  have raw : (Marked.base z).Coprime n := by
    rw [eq]
    have lo := w.lo
    have up := w.hi
    exact (Nat.Coprime.of_dvd_left (h.small c (by omega) (by omega)) h.wheel).mul_left w.cop
  have cop : (value n z).Coprime n :=
    Nat.Coprime.of_dvd_left (dvd_mul_right _ _)
      (show (value n z*radix n).Coprime n from ha.gcd_eq.symm.trans raw)
  have fail : ¬ value n z^(12*m) ≡ 1 [MOD p] := by
    intro hit
    apply avoid
    rw [← eq]
    apply ((ha.of_dvd h.dv).pow (12*m)).trans
    rw [mul_pow]
    simpa only [one_mul] using hit.mul_right (radix n^(12*m))
  obtain ⟨no,last,miss⟩ := h.reduce cop fail
  have reach : Dispatch.reached 16384 M n z := by
    refine ⟨hb,h.odd,hz,decide_eq_false ?_⟩
    intro hit
    exact no (Nat.ModEq.cancel_right_of_coprime raw.symm.gcd_eq_one (by rw [one_mul];exact hit))
  refine ⟨z,by_factor hm reach h.dv h.prime.one_lt ?_,raw,cop,gate,miss⟩
  rw [Nat.ModEq,Nat.mod_eq_of_lt h.prime.one_lt] at last
  exact last

theorem family (hm : 131072 ≤ M) (b : ℕ) (hx : 0 < x) :
    ∃ n p m, b ≤ n.size ∧ x.Coprime n ∧ x ∣ n-1 ∧ Trap n p m ∧ ∀ i < 8, ∃ z, Late M n i z := by
  obtain ⟨n,p,sz,h⟩ := construct (Nat.mul_pos hx (Nat.factorial_pos 1024))
    (fun _ lo hi => (Nat.dvd_factorial lo hi).trans (dvd_mul_left _ _)) (M+b)
  exact ⟨n,p,_,by omega,Nat.Coprime.of_dvd_left (dvd_mul_right _ _) h.wheel,
    (dvd_mul_right _ _).trans h.residue,h,fun _ hi => h.live hm (by omega) hi⟩

end BitRace.Replay.Composite.DeepHalf
