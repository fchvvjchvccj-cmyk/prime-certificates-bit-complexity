import tools.e3.LengthReduced

/-! 新旧回归。素指数反例的实际缩放固定为十列，每列 16384 位。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Focus EF.Criterion.MulDigit EF.Criterion.Mont
open Ternary
variable {K M p : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Front (Ternary.Coin.Place K M Q S))}

theorem solve [Fintype S] [Fintype Q] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (safe : T.Safe) (service : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.All T p)
    (cap : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (Coin.cap p.size))
    (other : OtherCases D T) (mersenne : MersenneCases D T) : D3.Frozen :=
  close hk hm safe service cap (reduce other mersenne)

theorem old_cases (ok : Installed (Coin.backend D T hk hm) P) :
    rejects (ones 220729) ∧
    (∀ b m, Hard M m b → ∀ z : Bits, (P.plan.tree (ones b)).accept z = false ∧
      (P.plan.tree (ones b)).time z + 1 < CM.V b) ∧
    (∀ b, 131072 ≤ b → 103 ∣ b → rejects (ones b)) := by
  constructor
  · rw [hit_ones];exact sample.composite
  constructor
  · intro b m h z
    obtain ⟨t,_,lt,a⟩ := stopped_ones ok h.large h.composite
    exact ⟨(a z).1,by rw [(a z).2];exact lt⟩
  · intro b lb div
    apply (hit_ones _).mpr
    intro pr
    have := (Nat.dvd_prime pr).mp div
    omega

abbrev exponent : ℕ := 147503
abbrev modulus : ℕ := 295007
theorem exponent_prime : Nat.Prime exponent := by unfold exponent;norm_num

theorem period : 2^exponent ≡ 1 [MOD modulus] := by
  have h := residue_ok 2 modulus 18 exponent (by decide)
  rw [show residue 2 modulus 18 exponent = 1 by decide +kernel] at h
  exact h.symm

theorem divides_ones (h : 2^b ≡ 1 [MOD d]) : d ∣ ones b :=
  (Nat.modEq_iff_dvd' (Nat.one_le_pow b 2 (by decide))).mp h.symm

theorem counter : modulus ∣ ones exponent ∧ ¬(ones exponent).Prime ∧
    ¬ rejects (ones exponent) ∧ (ones exponent).Coprime 111546435 := by
  have div : modulus ∣ ones exponent := divides_ones period
  refine And.intro div ?_
  constructor
  · intro hp
    have bad := (Nat.dvd_prime hp).mp div
    have large := Nat.lt_size.mp (show 19 < (ones exponent).size by rw [size_ones];decide)
    unfold modulus at *
    change 295007 = 1 ∨ 295007 = ones exponent at bad
    omega
  constructor
  · rw [hit_ones];exact not_not.mpr exponent_prime
  · apply clean_small (by decide) _ wheel_bound
    intro x hx le
    exact (exponent_prime.coprime_iff_not_dvd.mpr
      (fun h => (by decide : ¬exponent ≤ 102) ((Nat.le_of_dvd hx h).trans le))).symm

def shortValue (c : Bool) := if c then 154723 else 218141

theorem actual_value (c : Bool) {v : ℕ}
    (h : Marked.base [c] ≡ v * 2^163840 [MOD ones exponent]) :
    v ≡ shortValue c [MOD modulus] := by
  have a := (h.of_dvd counter.1).mul_right (2^131166)
  rw [mul_assoc,← pow_add,show 163840+131166=exponent*2 by decide,pow_mul] at a
  have b := (period.pow 2).mul_left v
  rw [one_pow,mul_one] at b
  apply (a.trans b).symm.trans
  have eq := (residue_ok 2 modulus 18 131166 (by decide)).symm.mul_left (Marked.base [c])
  exact eq.trans (by cases c <;> decide +kernel)

theorem never_pm (c : Bool) {v : ℕ}
    (h : Marked.base [c] ≡ v * 2^163840 [MOD ones exponent]) (j : ℕ) :
    ¬ v^(2^j) ≡ 1 [MOD ones exponent] ∧ ¬ v^(2^j)+1 ≡ 0 [MOD ones exponent] := by
  have unit : (shortValue c ^ 2)^exponent ≡ 1 [MOD modulus] := by
    have a := residue_ok (shortValue c ^ 2) modulus 18 exponent (by decide)
    rw [show residue (shortValue c ^ 2) modulus 18 exponent = 1 by cases c <;> decide +kernel] at a
    exact a.symm
  let x := (↑(shortValue c ^ 2 : ℕ) : ZMod modulus)
  have ord (i : ℕ) : orderOf x ∣ i ↔ (shortValue c ^ 2)^i ≡ 1 [MOD modulus] := by
    rw [orderOf_dvd_iff_pow_eq_one,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
  have bad (i : ℕ) (eq : v^(2^i) ≡ 1 [MOD ones exponent]) : False := by
    have a := ((actual_value c h).symm.pow _).trans (eq.of_dvd counter.1)
    have b : (shortValue c ^ 2)^(2^i) ≡ 1 [MOD modulus] := by
      rw [← pow_mul,mul_comm,pow_mul];simpa using a.pow 2
    have dv := Nat.dvd_gcd ((ord exponent).mpr unit) ((ord (2^i)).mpr b)
    rw [((by decide : Nat.Coprime exponent 2).pow_right i).gcd_eq_one] at dv
    exact (by cases c <;> decide +kernel : ¬(shortValue c ^ 2)^1 ≡ 1 [MOD modulus]) ((ord 1).mp dv)
  refine ⟨bad j,fun e => bad (j+1) ?_⟩
  rw [pow_succ,pow_mul,sq]
  have eq := e.mul_left (v^(2^j))
  rw [mul_add,mul_one,mul_zero] at eq
  rw [add_comm] at e
  exact Nat.ModEq.add_right_cancel' _ (eq.trans e.symm)

open BitRace.Marked.MontGuard

theorem scaled_rep (hn : Odd n) (x K E : ℕ) (h : K*limbs n.size K = E) :
    x ≡ Marked.MontGuard.decode n ((2^K)^limbs n.size K) x * 2^E [MOD n] := by
  have unit := ((Nat.coprime_two_left.mpr hn).pow_left K).pow_left (limbs n.size K)
  rw [← h,pow_mul]
  exact Marked.MontGuard.represented hn.pos unit

theorem no_exit (c : Bool) (j : ℕ) :
    let n := ones exponent
    let v := Marked.MontGuard.decode n ((2^16384)^limbs n.size 16384) (Marked.base [c])
    ¬ v^(2^j) ≡ 1 [MOD n] ∧ ¬ v^(2^j)+1 ≡ 0 [MOD n] := by
  intro n v
  exact never_pm c (v:=v) (scaled_rep (odd_ones exponent_prime.pos) (Marked.base [c])
    16384 163840 (by rw [size_ones];decide)) j

theorem clock_example :
    limbs exponent 16384 = 10 ∧ CM.V exponent = 14505240305 ∧
    fiveCost 16384 10 3188 = 15670853688 ∧ bound exponent = 863335266 := by
  have v : CM.V exponent = 14505240305 := by
    iterate 12 rw [CM.V_step (by decide)]
    rw [CM.V_small (by decide)]
    decide +kernel
  rw [v]
  decide +kernel

end BitRace.Replay.Composite.LengthGate
