import tools.e3.JointCount
namespace BitRace.Joint
open Signed Finset

theorem envelope {B a d o : ℕ} (h : Odd d) (t : ℕ)
    (hit : o ∣ B*d) (side : o ∣ B*a*2^t) : o ∣ B*a := by
  apply maximal (d:=d) (a:=2^t) _ side ((Nat.coprime_two_left.mpr h).pow_left t)
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left hit _

theorem saturated {n q e x : ℕ} (dv : q^e ∣ n) {r : ℕ}
    (odd : Odd r) (co : r.Coprime n) (hit : D (x:ZMod n) r=0) (d : q ∣ x) :
    q^e ∣ x :=
  primary dv x (simple odd ((ZMod.isUnit_iff_coprime r n).mpr co) hit) d

theorem common {n : ℕ} (big : 1<n) {S : Finset ℕ} {U : ℕ → ZMod n}
    (h : ∀ i ∈ S, U i ^ 2 ∣ U i) (nz : ∏ i ∈ S, U i ≠ 0) :
    ∃ q, ∃ d : q ∣ n, q.Prime ∧ ∀ i ∈ S, ZMod.castHom d (ZMod q) (U i) ≠ 0 := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨I,m,miss⟩ := visible (joint h) nz
  let K := ZMod n ⧸ I
  let : Field K := Ideal.Quotient.field I
  let f : ZMod n →+* K := Ideal.Quotient.mk I
  let q := ringChar K
  have dv : q ∣ n := (CharP.cast_eq_zero_iff K q n).mp (by rw [← map_natCast f,ZMod.natCast_self,map_zero])
  let : NeZero q := ⟨by rintro eq; rw [eq,zero_dvd_iff] at dv; omega⟩
  refine ⟨q,dv,(CharP.char_is_prime_of_pos K q).out,?_⟩
  intro i hi zero
  rw [← ZMod.natCast_zmod_val (U i),map_natCast,ZMod.natCast_eq_zero_iff] at zero
  have kill : f (U i)=0 := by
    rw [← ZMod.natCast_zmod_val (U i),map_natCast]
    exact (CharP.cast_eq_zero_iff K q _).mpr zero
  apply miss
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (∏ i ∈ S, U i)=0
  rw [map_prod]
  exact prod_eq_zero hi kill
end BitRace.Joint
