import BitRace.Replay.CharacterMatch

/-! Prime auxiliary moduli of index two can always use the sign
test. Two full prime leaves with coprime half-periods need just
one joint norm. -/
namespace BitRace.PowerClass.Sign
variable {n q r : ℕ}

theorem order_test (pr : q.Prime) (odd : Odd q) (base : Odd n)
    (cop : n.Coprime q) (half : q.totient = 2*period n q) :
    jacobiSym (signed q) n = 1 := by
  let : Fact q.Prime := ⟨pr⟩
  have nz : (n:ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact pr.coprime_iff_not_dvd.mp cop.symm
  have e : q/2 = period n q := by
    rw [Nat.totient_prime pr] at half
    have := Nat.odd_iff.mp odd
    omega
  rw [reciprocity odd base,← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_one_iff' q nz,
    ZMod.euler_criterion q nz,e,period,pow_orderOf_eq_one]

theorem full_negative (pr : q.Prime) (odd : Odd q) (base : Odd n)
    (cop : n.Coprime q) (full : period n q = q.totient) :
    jacobiSym (signed q) n = -1 := by
  let : Fact q.Prime := ⟨pr⟩
  have nz : (n:ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact pr.coprime_iff_not_dvd.mp cop.symm
  rw [reciprocity odd base,← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_neg_one_iff',
    ZMod.euler_criterion q nz]
  intro eq
  have dv : period n q ∣ q/2 := orderOf_dvd_of_pow_eq_one eq
  rw [full,Nat.totient_prime pr] at dv
  have := pr.one_lt
  have := Nat.odd_iff.mp odd
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) dv

theorem source (pr : q.Prime) (odd : Odd q) :
    ∃ u : ℕ, u < 2*q ∧ u.Coprime q ∧ Odd u ∧ jacobiSym (signed q) u = -1 := by
  let : Fact q.Prime := ⟨pr⟩
  have not_two : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    have := Nat.odd_iff.mp odd
    omega
  obtain ⟨x,bad⟩ := FiniteField.exists_nonsquare not_two
  obtain ⟨u,lo,hu,e⟩ : ∃ u : ℕ, u < 2*q ∧ Odd u ∧ (u:ZMod q) = x := by
    have l := ZMod.val_lt x
    rw [Nat.odd_iff] at odd
    by_cases a : x.val%2=1
    · exact ⟨x.val,by omega,Nat.odd_iff.mpr a,ZMod.natCast_zmod_val _⟩
    exact ⟨x.val+q,by omega,Nat.odd_iff.mpr (by omega),by simp⟩
  have cop : u.Coprime q := by
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    rw [← ZMod.natCast_eq_zero_iff,e]
    exact fun z => bad (by rw [z];exact ⟨0,by simp⟩)
  refine ⟨u,lo,cop,hu,?_⟩
  rwa [reciprocity odd hu,← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_neg_one_iff',e]

theorem half_test (pr : q.Prime) (odd : Odd q) (base : Odd n)
    (cop : n.Coprime q) (size : q.totient = 2*period n q) :
    ∃ u < 2*q, Half n q u (signed q) := by
  obtain ⟨u,lo,unit,hi,neg⟩ := source pr odd
  exact ⟨u,lo,pr.one_lt,cop,size,Or.inr ⟨q,odd,dvd_refl _,rfl⟩,
    order_test pr odd base cop size,unit,hi,neg⟩

theorem both (a : q.Prime) (b : r.Prime) (qa : Odd q) (rb : Odd r)
    (odd : Odd n) (c : n.Coprime q) (d : n.Coprime r)
    (full : period n q = q.totient) (right : period n r = r.totient) :
    Match n q r (signed q) (signed r) :=
  ⟨Or.inr ⟨q,qa,dvd_refl _,rfl⟩,Or.inr ⟨r,rb,dvd_refl _,rfl⟩,
    full_negative a qa odd c full,full_negative b rb odd d right⟩

end BitRace.PowerClass.Sign
