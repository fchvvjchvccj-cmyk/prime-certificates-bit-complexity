import BitRace.Replay.OffsetRatio

/-! Enough consecutive units rule out three factors, with
multiplicity. A remaining square is explicitly checked. -/
namespace BitRace.Offset

variable {n y k p q : ℕ}

def Window (n y k : ℕ) := ∀ i, i < 2*k → (y+i).Coprime n

theorem large (h : Window n y k) (pr : p.Prime) (dv : p ∣ n) : 2*k < p := by
  let : Fact p.Prime := ⟨pr⟩
  by_contra! le
  let i := (-(y:ZMod p)).val
  have low : i < 2*k := (ZMod.val_lt _).trans_le le
  apply pr.coprime_iff_not_dvd.mp ((h i low).of_dvd_right dv).symm
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,show (i:ZMod p) = -(y:ZMod p) from
    ZMod.natCast_zmod_val _,add_neg_cancel]

theorem pair_of_composite (hn : 1 < n) (size : n < k^3) (unit : Window n y k)
    (ns : n.sqrt^2 ≠ n) (bad : ¬ n.Prime) :
    ∃ p q : ℕ, n = p*q ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ p < k^2 ∧ q < k^2 := by
  let p := n.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  obtain ⟨q,eq⟩ := Nat.minFac_dvd n
  change n = p*q at eq
  have lp : 2*k < p := large unit pp (Nat.minFac_dvd n)
  have dv : q ∣ n := ⟨p,eq.trans (mul_comm _ _)⟩
  have ne : q ≠ 1 := by
    intro h
    rw [h,mul_one] at eq
    apply bad
    rwa [eq]
  have pos : 0 < q := Nat.pos_of_dvd_of_pos dv (by omega)
  have sq : q < k^2 := by
    by_contra! no
    rw [pow_succ',eq] at size
    exact size.not_ge (Nat.mul_le_mul (by omega) no)
  have qp : q.Prime := by
    by_contra comp
    have low := large unit (Nat.minFac_prime ne) ((Nat.minFac_dvd q).trans dv)
    exact sq.not_ge ((Nat.pow_le_pow_left (by omega : k ≤ q.minFac) 2).trans
      (Nat.minFac_sq_le_self pos comp))
  have lq := large unit qp dv
  have sp : p < k^2 := by
    by_contra! no
    rw [pow_succ,eq] at size
    exact size.not_ge (Nat.mul_le_mul no (by omega))
  refine ⟨p,q,eq,pp,qp,?_,sp,sq⟩
  intro same
  apply ns
  rw [eq,same,Nat.sqrt_eq,pow_two]

theorem incompatible (eq : n = p*q) (pp : p.Prime) (qp : q.Prime)
    (a : p-1 ∣ n-1) (b : q-1 ∣ n-1) : p = q := by
  have hp := pp.one_lt
  have hq := qp.one_lt
  have u : p*q-1 = (p-1)*q+(q-1) := by rw [Nat.sub_mul,one_mul];have := Nat.le_mul_of_pos_left q pp.pos;omega
  have v : p*q-1 = (q-1)*p+(p-1) := by
    rw [Nat.sub_mul,one_mul,mul_comm q p]
    have := Nat.le_mul_of_pos_right p qp.pos
    omega
  rw [eq,u,Nat.dvd_add_right (dvd_mul_right _ _)] at a
  rw [eq,v,Nat.dvd_add_right (dvd_mul_right _ _)] at b
  have := Nat.dvd_antisymm a b
  omega

end BitRace.Offset
