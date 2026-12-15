import BitRace.Replay.AtomSelection

/-! An implicit coordinate directed graph. Each row chooses its own
two smaller parents. No determinant, exponent projection loop or
full discrete logarithm table appears in the check. -/
namespace BitRace.ShortSeeds.Atoms
open Finset

structure Plan where
  nodes : Finset ℕ
  parent : ℕ → ℕ
  label : ℕ → ℕ
  atoms : Finset ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ

namespace Plan
variable (P : Plan) {n F H k : ℕ}

def localRow (n t : ℕ) := P.parent t ∈ P.nodes ∧ t-P.parent t ∈ P.nodes ∧
  0 < P.parent t ∧ P.parent t < t ∧
  P.label (P.parent t) * P.label (t-P.parent t) ≡ P.label t [MOD n]

def fit (n : ℕ) := P.label 0 = 1 ∧ ∀ t ∈ P.nodes, 2 ≤ t → P.localRow n t

theorem read (h : P.fit n) {t : ℕ} (mem : t ∈ P.nodes) :
    (P.label 1 : ZMod n)^t = P.label t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases small : t < 2
    · interval_cases t
      · rw [pow_zero,h.1,Nat.cast_one]
      · exact pow_one _
    obtain ⟨ha,hb,lo,lt,eq⟩ := h.2 t mem (by omega)
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
    rw [Nat.cast_mul,← ih (P.parent t) lt ha,← ih (t-P.parent t) (by omega) hb,
      ← pow_add,Nat.add_sub_of_le lt.le] at e
    exact e

def access (n : ℕ) := ∀ a ∈ P.atoms,
    P.left a ∈ P.nodes ∧ P.right a ∈ P.nodes ∧
    P.label (P.left a) ≡ a*P.label (P.right a) [MOD n]

theorem support (hn : 2 ≤ n) (h : P.fit n) (cover : P.access n)
    (law : (P.label 1 : ZMod n)^(n-1) = 1) : Supports (P.label 1 : ZMod n) P.atoms := by
  intro a ha
  obtain ⟨le,ri,eq⟩ := cover a ha
  have mem : member (P.label 1:ZMod n) (P.label (P.right a)) := ⟨_,P.read h ri⟩
  apply (reversible (by omega : 0 < n-1) law mem _).mp
  rw [← Nat.cast_mul,← (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq]
  exact ⟨_,P.read h le⟩

def proper (n F : ℕ) := ∀ p ∈ F.primeFactors,
    (n-1)/p ∈ P.nodes ∧ n.Coprime (P.label ((n-1)/p)-1)

theorem common (hn : 2 ≤ n) (h : P.fit n) (fac : F ∣ n-1) (sep : P.proper n F)
    (law : (P.label 1 : ZMod n)^(n-1) = 1) : Fourth.Common n F := by
  intro q pr dv
  let : Fact q.Prime := ⟨pr⟩
  let g := (P.label 1:ZMod q)
  let φ := ZMod.castHom dv (ZMod q)
  have eq : g^(n-1) = 1 := by simpa only [map_pow,map_natCast,map_one,g] using congrArg φ law
  have pos : 0 < n-1 := by omega
  have nz : g ≠ 0 := fun e => by rw [e,zero_pow pos.ne'] at eq;exact zero_ne_one eq
  apply dvd_trans _ (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))
  apply Column.full_factor pos (orderOf_dvd_iff_pow_eq_one.mpr eq) fac
  intro p hp sub
  obtain ⟨mem,clean⟩ := sep p hp
  have e : g^((n-1)/p) = P.label ((n-1)/p) := by
    simpa only [map_pow,map_natCast,g] using congrArg φ (P.read h mem)
  rw [orderOf_dvd_iff_pow_eq_one.mp sub] at e
  have ge : 1 ≤ P.label ((n-1)/p) := by
    by_contra! no
    rw [show P.label ((n-1)/p) = 0 by omega,Nat.cast_zero] at e
    exact one_ne_zero e
  apply pr.coprime_iff_not_dvd.mp (clean.of_dvd_left dv)
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub ge,Nat.cast_one,← e,sub_self]

def accepts (n F H k : ℕ) :=
  2 ≤ n ∧ n ≤ F^4 ∧ F ∣ n-1 ∧ n-1 ∈ P.nodes ∧ P.label (n-1) = 1 ∧
  P.fit n ∧ P.access n ∧ P.proper n F ∧ Suitable P.atoms H ∧ Enough n H k P.atoms.card

theorem sound (yes : P.accepts n F H k) : n.Prime := by
  obtain ⟨hn,size,fac,mem,one,h,a,b,t,cap⟩ := yes
  have law : (P.label 1 : ZMod n)^(n-1) = 1 := by rw [P.read h mem,one,Nat.cast_one]
  exact prime hn law (P.support hn h a law) t cap (P.common hn h fac b law) size

end Plan
end BitRace.ShortSeeds.Atoms
