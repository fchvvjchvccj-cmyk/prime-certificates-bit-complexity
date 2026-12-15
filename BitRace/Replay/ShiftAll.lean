import BitRace.Replay.ShiftEval
import BitRace.Replay.ShiftCore

/-! A single vector works simultaneously for every shift outside
the n-orbit. This is a supply theorem, not a timed generator. -/
namespace BitRace.PowerClass.Shift
open Finset Polynomial
variable {n h : ℕ} {A : Finset ℕ}

def Outside (n h : ℕ) (A : Finset ℕ) := ∀ a ∈ A, ¬ Orbit n h a

theorem supply (pr : n.Prime) (hi : 1 < h) (cp : n.Coprime h)
    (away : Outside n h A) : ∃ f, Valid n h A f := by
  let : Fact n.Prime := ⟨pr⟩
  let K := AlgebraicClosure (ZMod n)
  let φ := algebraMap (ZMod n) K
  have pos : 0 < h := by omega
  let : NeZero (h:K) := ⟨by
    rw [Ne,CharP.cast_eq_zero_iff K n]
    exact pr.coprime_iff_not_dvd.mp cp⟩
  obtain ⟨P,ok⟩ := available pr hi cp
  obtain ⟨f,short,sel⟩ := picker ok
  obtain ⟨_,_,mon,deg,div,step⟩ := ok
  have q := mon.map φ
  have d := (mon.natDegree_map φ).trans deg
  have nz : (P.map φ).degree ≠ 0 := by
    rw [degree_eq_natDegree q.ne_zero,d]
    exact_mod_cast (live pos cp).ne'
  obtain ⟨u,root⟩ := IsAlgClosed.exists_root _ nz
  have primitiveAt (x : K) (r : (P.map φ).eval x = 0) : IsPrimitiveRoot x h := by
    have rt := IsRoot.dvd (show (P.map φ).IsRoot x from r) (Polynomial.map_dvd φ div)
    rwa [map_cyclotomic,isRoot_cyclotomic_iff] at rt
  have hu := primitiveAt u root
  have nonzero : f ≠ 0 := by
    intro eq
    have one := (sel K φ u hu.pow_eq_one).1 root
    rw [eq,Polynomial.map_zero,eval_zero] at one
    exact zero_ne_one one
  have shift := Polynomial.map_dvd φ step
  rw [map_comp,Polynomial.map_pow,map_X] at shift
  refine ⟨f,hi,cp,short,⟨f.natDegree,isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr nonzero)⟩,?_,?_⟩
  · apply eq_of_points φ pos hu (narrow hi _ f) short
    intro x hx
    rw [evaluation φ hx,fold hx,stable φ f]
    rcases eq_or_ne ((P.map φ).eval x) 0 with z|u
    · rw [(sel K φ x hx).1 z,one_pow]
    · rw [(sel K φ x hx).2 u,zero_pow pr.ne_zero]
  · intro a ha
    apply dvd_of_points φ pos hu
    intro x hx
    rw [Polynomial.map_mul,eval_mul,evaluation φ hx]
    rcases eq_or_ne ((P.map φ).eval x) 0 with r|r
    · have power : (x^a)^h=1 := by rw [← pow_mul,mul_comm,pow_mul,hx,one_pow]
      have miss : (P.map φ).eval (x^a) ≠ 0 := fun hit =>
        away a ha (contained pos (primitiveAt x r) q.ne_zero d shift r hit)
      rw [(sel K φ (x^a) power).2 miss,mul_zero]
    · rw [(sel K φ x hx).2 r,zero_mul]

end BitRace.PowerClass.Shift
