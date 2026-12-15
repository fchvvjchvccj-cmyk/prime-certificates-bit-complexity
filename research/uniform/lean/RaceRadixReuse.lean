import RaceRadixSieve

/-! 只需保留模整个表的四个系数剩余类。负值不能直接取绝对值后搬用。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Radix

theorem transport {s : List Mask} {P : ℕ} {M A B C m a b c L : ℤ} {k : ℕ}
    (div : ∀ q ∈ s, q.1 ∣ P)
    (hm : M ≡ m [ZMOD P]) (ha : A ≡ a [ZMOD P]) (hb : B ≡ b [ZMOD P])
    (hc : C ≡ c [ZMOD P]) (pos : L≤A*M+C+1) (old : L≤a*m+c+1)
    (good : cover s m a b c L k=true) : cover s M A B C L k=true := by
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨q,hq,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp good i hi)
  let t := (i:ℤ)-L+1
  have eq : delta M A B C t ≡ delta m a b c t [ZMOD P] :=
    ((hb.sub (hm.mul (Int.ModEq.refl t))).pow 2).add
      ((Int.ModEq.refl 12).mul (((ha.mul hm).add hc).add (Int.ModEq.refl t)))
  have pp : 0≤delta M A B C t := by
    unfold delta t
    linarith [sq_nonneg (B-M*((i:ℤ)-L+1))]
  have po : 0≤delta m a b c t := by
    unfold delta t
    linarith [sq_nonneg (b-m*((i:ℤ)-L+1))]
  have hr : (delta M A B C t).natAbs ≡ (delta m a b c t).natAbs [MOD P] := by
    apply Int.natCast_modEq_iff.mp
    rwa [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg pp,abs_of_nonneg po]
  apply List.any_eq_true.mpr
  refine ⟨q,hq,?_⟩
  change q.2.testBit ((delta M A B C t).natAbs%q.1)=true
  rw [show (delta M A B C t).natAbs%q.1=(delta m a b c t).natAbs%q.1 from
    hr.of_dvd (div q hq)]
  exact e

theorem familyCuts {v : ℤ} (p : 1≤v) :
    Cuts (478753597785672006*v^6) (83047723206*v^3) (549829*v) 0
      208 361 (399267901*v^3) (690147285*v^3) (332190892824*v^3) := by
  have e : 1≤v^3 := one_le_pow₀ p
  have f : v≤v^3 := by simpa using pow_le_pow_right₀ p (by decide : 1≤3)
  have g : v^3≤v^4 := pow_le_pow_right₀ p (by decide)
  have h : v^4≤v^6 := pow_le_pow_right₀ p (by decide)
  have i : v^6≤v^9 := pow_le_pow_right₀ p (by decide)
  constructor <;> linarith only [p,e,f,g,h,i]

def period : ℕ := 3465540065

set_option exponentiation.threshold 50000 in
theorem stride (i : ℕ) : (7:ℤ)^(45540*i) ≡ 1 [ZMOD period] := by
  have base : (7:ℤ)^45540 ≡ 1 [ZMOD period] := by
    unfold Int.ModEq period
    decide +kernel
  rw [pow_mul]
  simpa using base.pow i
end BitRace.OrbitEnd.Joint.SumGate.Radix
