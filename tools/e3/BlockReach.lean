import tools.e3.BlockFamily

/-! 强伪素数上保留每种目标类中的实际标记字。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}

theorem Liar.cop (a : Liar h r n) (hx : 0 < x) (sm : x ≤ 2*r) : x.Coprime n := by
  apply Nat.coprime_of_dvd
  exact fun q hp dv => a.skip q hp.one_lt ((Nat.le_of_dvd hx dv).trans sm)

theorem Liar.live (a : Liar h r n) (wide : 1024 ≤ 2*r) (hm : M ≤ n.size)
    {i : ℕ} (hi : i < 8) :
    ∃ z, Dispatch.reached 16384 M n z ∧ Marked.base z%64/8=i ∧
      (Marked.base z).Coprime n ∧ (value n z).Coprime n := by
  obtain ⟨w⟩ := pair a.big (a.cop (by decide) (by omega)) hi
  have huge : 1024^12 < n := by
    have lt := Nat.lt_size.mp (by have := a.big;omega : 121 < n.size)
    exact lt_of_lt_of_le (by decide) lt
  have choice : ∃ d, (d=w.c ∨ d=w.c+64) ∧ ¬ (d*w.y)^12 ≡ (radix n)^12 [MOD n] := by
    by_contra! all
    have eq := (all w.c (.inl rfl)).trans (all (w.c+64) (.inr rfl)).symm
    rw [mul_pow,mul_pow] at eq
    have cc := Nat.ModEq.cancel_right_of_coprime (w.cop.pow_left 12).symm.gcd_eq_one eq
    have upper := (Nat.pow_le_pow_left w.hi 12).trans_lt huge
    have lower := Nat.pow_lt_pow_left (by omega : w.c < w.c+64) (by decide : 12 ≠ 0)
    exact lower.ne (cc.eq_of_lt_of_lt (lower.trans upper) upper)
  obtain ⟨d,hd,miss⟩ := choice
  obtain ⟨z,len,eq,tag⟩ := w.words d hd
  have raw : (Marked.base z).Coprime n := by
    rw [eq]
    have := w.lo
    have := w.hi
    exact (a.cop (by omega : 0 < d) (by omega)).mul_left w.cop
  have cr : (radix n).Coprime n := by
    unfold radix
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr a.odd
  have ha : Marked.base z ≡ value n z * radix n [MOD n] := represented a.odd.pos cr
  have unit := Nat.Coprime.of_dvd_left (dvd_mul_right _ _)
    (show (value n z*radix n).Coprime n from ha.gcd_eq.symm.trans raw)
  refine ⟨z,⟨hm,a.odd,len,decide_eq_false ?_⟩,tag,raw,unit⟩
  intro hit
  have no : (value n z)^12 ≡ 1 [MOD n] :=
    Nat.ModEq.cancel_right_of_coprime raw.symm.gcd_eq_one (by rw [one_mul];exact hit)
  apply miss
  rw [← eq]
  apply (ha.pow 12).trans
  rw [mul_pow]
  simpa only [one_mul] using no.mul_right (radix n^12)

theorem selected (hh : 2 ≤ h) (oh : Odd h) (hx : 0 < x)
    (M b : ℕ) (f : Octant.Target 16384) :
    ∃ n r z, b < n.size ∧ Liar h r n ∧ x.Coprime n ∧
      Dispatch.reached 16384 M n z ∧ Octant.pick f n z = true ∧
      (Marked.base z).Coprime n ∧ (value n z).Coprime n := by
  obtain ⟨r,n,lt,sz,a⟩ := family hh oh (b+M+x+1024)
  obtain ⟨z,live,tag,raw,unit⟩ := a.live (by omega) (by omega : M ≤ n.size)
    (f (MulDigit.digit 16384 n)).isLt
  refine ⟨n,r,z,by omega,a,a.cop hx (by omega),live,?_,raw,unit⟩
  apply decide_eq_true
  apply Fin.ext
  rw [Marked.base] at tag
  change OrderSample.base z % 8 = (f (MulDigit.digit 16384 n)).val
  omega

end BitRace.Replay.Composite.Early
