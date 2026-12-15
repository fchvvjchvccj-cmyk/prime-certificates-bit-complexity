import tools.e3.CoverBox

/-! 素数位长全一合数漏过两种缩放标记的费马检查后，每个素因子的余因子均有三次下界。 -/
namespace BitRace.Replay.Composite.CoverOrder
open ShapeTest.Power BitRace.Marked.MontGuard
variable {b p q n t : ℕ}

theorem two (hb : b.Prime) : Pass (ones b) 2 := by
  let : Fact b.Prime := ⟨hb⟩
  have h : 2^b ≡ 2 [MOD b] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow]
    exact ZMod.pow_card _
  have ge : 2 ≤ 2^b :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ b from hb.pos)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' ge).mp h.symm
  refine ⟨Nat.coprime_two_left.mpr (odd_ones hb.pos),?_⟩
  rw [show ones b - 1=b*k by unfold ones;omega,pow_mul]
  simpa only [one_pow] using (period_ones b).pow k

theorem recover {x R : ℕ} (hn : 1 < n) (co : x.Coprime n) (hr : Pass n R)
    (pass : (decode n R x)^(n+1) ≡ (decode n R x)^2 [MOD n]) : Pass n x := by
  have hx := represented (x:=x) (by omega : 0 < n) hr.1
  have u : R^(n+1) ≡ R^2 [MOD n] := by
    rw [show n+1=n-1+2 by omega,pow_add]
    simpa only [one_mul] using hr.2.mul_right (R^2)
  have h : x^(n+1) ≡ x^2 [MOD n] := by
    apply (hx.pow _).trans
    apply Nat.ModEq.trans _ (hx.pow _).symm
    rw [mul_pow,mul_pow]
    exact pass.mul u
  rw [show n+1=n-1+2 by omega,pow_add] at h
  exact ⟨co,Nat.ModEq.cancel_right_of_coprime (co.pow_left 2).symm (by simpa using h :
    x^(n-1)*x^2 ≡ 1*x^2 [MOD n])⟩

def Both (n R : ℕ) := ∀ c : Bool, let v := decode n R (Marked.base [c])
  v^(n+1) ≡ v^2 [MOD n]

theorem boundary (hb : 8 ≤ b) (miss : ¬ JetGate.refuses b)
    (room : 27 < JetGate.floor b) (hp : p.Prime) (eq : ones b=p*q)
    (large : 1026^t < p) (E : ℕ) (pass : Both (ones b) (2^E)) :
    (t+1)^3 ≤ Nat.gcd (p-1) (q-1) := by
  have hn : 1 < ones b := by
    have := Nat.lt_size.mp (show 1 < (ones b).size by rw [size_ones];omega)
    omega
  have a := two (b:=b) (not_not.mp (fun h => miss (.inl h)))
  have raw (c : Bool) : Pass (ones b) (Marked.base [c]) :=
    recover hn (JetGate.coprime_below hb miss (by cases c <;> decide +kernel)
      (lt_of_le_of_lt (by cases c <;> decide +kernel : Marked.base [c] ≤ 27) room))
      (a.pow E) (pass c)
  exact triple hp eq hn large a (raw false) (raw true)

theorem cubic (large : 240 ≤ b) (proper : 1 < q) (miss : ¬ JetGate.refuses b)
    (room : 27 < JetGate.floor b) (hp : p.Prime) (eq : ones b=p*q)
    (E : ℕ) (pass : Both (ones b) (2^E)) : (b/12+1)^3 < q := by
  let r := b/12
  have lt (j : ℕ) (h : 20 ≤ j) : 2*(j+1)^3 ≤ 2^j := by
    induction j,h using Nat.le_induction with
    | base => decide
    | succ j h ih =>
      rw [pow_succ 2 j]
      have f := Nat.sub_add_cancel h
      generalize j-20 = u at f
      rw [← f] at ih ⊢
      nlinarith [Nat.zero_le (u^2),Nat.zero_le (u^3)]
  by_contra! h
  have hi : 1026^r < p := by
    by_contra! bad
    have ps : p ≤ 2^(11*r) := by
      rw [pow_mul]
      exact bad.trans (Nat.pow_le_pow_left (by decide) _)
    have qs := (Nat.mul_le_mul_left 2 h).trans (lt r (by unfold r;omega))
    have u := Nat.mul_le_mul ps qs
    rw [← pow_add] at u
    have v := u.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 11*r+r ≤ b by unfold r;omega))
    rw [show p*(2*q)=2*(p*q) by ring,← eq] at v
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ b by omega)
    unfold ones at v
    omega
  have g := boundary (by omega) miss room hp eq hi E pass
  have cap := Nat.le_of_dvd (by omega : 0 < q-1) (Nat.gcd_dvd_right (p-1) (q-1))
  unfold r at g
  omega

end BitRace.Replay.Composite.CoverOrder
