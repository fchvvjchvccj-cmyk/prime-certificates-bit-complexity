import BitRace.CharacterRace

/-! A stock of verified small norm equations may be reused across
many character conditions. Only the factor being cancelled needs
to be a unit modulo the input. -/
namespace BitRace.PowerClass.Sign
open Finset
variable {n p : ℕ} {D E : ℤ}

def LocalSquare (n : ℕ) (D : ℤ) := ∀ p : ℕ, p.Prime → p ∣ n → IsSquare (D : ZMod p)

theorem LocalSquare.of_norm {w : Pair} (h : Verified n D w) : LocalSquare n D :=
  fun _ hp d => square hp d h

theorem LocalSquare.not_neg (ok : LocalSquare n D) (hp : p.Prime) (dvd : p ∣ n) :
    jacobiSym D p ≠ -1 := by
  let : Fact p.Prime := ⟨hp⟩
  exact fun hit => ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hit (ok p hp dvd)

theorem LocalSquare.mul (a : LocalSquare n D) (b : LocalSquare n E) :
    LocalSquare n (D*E) := by
  intro p hp dv
  obtain ⟨s,hs⟩ := a _ hp dv
  obtain ⟨t,ht⟩ := b _ hp dv
  refine ⟨s*t,?_⟩
  rw [Int.cast_mul,hs,ht]
  ring

theorem LocalSquare.one (n : ℕ) : LocalSquare n 1 := by
  intro p _ _
  exact ⟨1,by simp⟩

theorem LocalSquare.prod {ι : Type} (S : Finset ι) (d : ι → ℤ)
    (items : ∀ j ∈ S, LocalSquare n (d j)) : LocalSquare n (∏ j ∈ S, d j) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty];exact one _
  | @insert i s fresh ih =>
    rw [prod_insert fresh]
    exact (items _ (mem_insert_self _ _)).mul (ih fun j h => items _ (mem_insert_of_mem h))

theorem LocalSquare.cancel {u v : ℤ} (ok : LocalSquare n E) (unit : n.Coprime v.natAbs)
    (eq : v^2*D = u^2*E) : LocalSquare n D := by
  intro p hp dvd
  let : Fact p.Prime := ⟨hp⟩
  have nz : (v : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
    exact hp.coprime_iff_not_dvd.mp (unit.of_dvd_left dvd)
  obtain ⟨x,hit⟩ := ok _ hp dvd
  have e := congrArg (fun z : ℤ => (z:ZMod p)) eq
  simp only [Int.cast_mul,Int.cast_pow,hit] at e
  refine ⟨(u:ZMod p)*x/v,?_⟩
  rw [← pow_two,div_pow,eq_div_iff (pow_ne_zero 2 nz)]
  linear_combination e

structure Stock (m : ℕ) where
  d : Fin m → ℤ
  w : Fin m → Pair

structure Recipe (m : ℕ) where
  used : Finset (Fin m)
  top : ℤ
  bottom : ℤ

variable {m : ℕ} {A : Stock m} {R : Recipe m}

def Paid (n : ℕ) (A : Stock m) := ∀ j, Verified n (A.d j) (A.w j)

def Claims (n : ℕ) (A : Stock m) (R : Recipe m) (D : ℤ) :=
  n.Coprime R.bottom.natAbs ∧ R.bottom^2*D = R.top^2*(∏ i ∈ R.used, A.d i)

theorem Claims.gives (valid : Paid n A) (ok : Claims n A R D) : LocalSquare n D :=
  (LocalSquare.prod R.used A.d (fun i _ => LocalSquare.of_norm (valid i))).cancel ok.1 ok.2

theorem shared {a b c : ℤ} (l : LocalSquare n (a*b)) (r : LocalSquare n (a*c))
    (unit : n.Coprime a.natAbs) : LocalSquare n (b*c) :=
  (l.mul r).cancel (u := 1) unit (by ring)

end BitRace.PowerClass.Sign
