import LatticeFinish
import tools.e3.TwinFrob

namespace BitRace.DualGate
open LatticeEnd

def val (x : ℕ) := x.factorization 2
def modulus (n F H : ℕ) := 2^(max (val (n-1)) (val (n+1))+1)*(F*H)

structure Data (n F H : ℕ) : Prop where
  big : 1 < n
  odd : Odd n
  left : F ∣ n-1
  right : H ∣ n+1
  fo : Odd F
  ho : Odd H

structure Hit (n F H p : ℕ) : Prop where
  prime : p.Prime
  dv : p ∣ n
  left : F ∣ p-1
  right : H ∣ p+1
  neg : val (p-1) = val (n-1)
  pos : val (p+1) = val (n+1)

variable {n F H p : ℕ}
theorem equalTwo {x y : ℕ} (a : x≠0) (b : y≠0) (e : val x=val y) :
    x ≡ y [MOD 2^(val y+1)] := by
  have t (z : ℕ) (h : z≠0) : z ≡ 2^val z [MOD 2^(val z+1)] := by
    have u : z / 2^val z ≡ 1 [MOD 2] := Nat.odd_iff.mp
      (Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two h))
    have q := u.mul_left' (2^val z)
    unfold val at q
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd z 2),mul_one,← pow_succ] at q
    exact q
  have r := t x a
  rw [e] at r
  exact r.trans (t y b).symm

theorem compat (d : Data n F H) : F.Coprime H ∧ n.Coprime (modulus n F H) := by
  have c : F.Coprime H := by
    have k := Nat.coprime_two_left.mpr d.fo
    apply Nat.coprime_of_dvd
    intro q h f g
    have a := Nat.dvd_sub (g.trans d.right) (f.trans d.left)
    rw [show n+1-(n-1)=2 by have := d.big; omega] at a
    exact h.not_dvd_one (by rw [← k.gcd_eq_one];exact Nat.dvd_gcd a f)
  have a : n.Coprime (n-1) := (Nat.coprime_self_sub_right (by have := d.big;omega)).mpr (Nat.coprime_one_right n)
  have b : n.Coprime (n+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  exact ⟨c, ((Nat.coprime_two_left.mpr d.odd).symm.pow_right _).mul_right
    ((a.of_dvd_right d.left).mul_right (b.of_dvd_right d.right))⟩

theorem aligned (d : Data n F H) (w : Hit n F H p) : p ≡ n [MOD modulus n F H] := by
  have b := d.big
  have g := w.prime.one_lt
  have minus {m : ℕ} (h : p-1 ≡ n-1 [MOD m]) : p ≡ n [MOD m] := by
    simpa [Nat.sub_add_cancel (show 1≤p by omega), Nat.sub_add_cancel (show 1≤n by omega)]
      using h.add_right 1
  have plus {m : ℕ} (h : p+1 ≡ n+1 [MOD m]) : p ≡ n [MOD m] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) h
  have k := Nat.coprime_two_left.mpr (d.fo.mul d.ho)
  unfold modulus
  apply (Nat.modEq_and_modEq_iff_modEq_mul (k.pow_left _)).mp
  constructor
  · rcases le_total (val (n-1)) (val (n+1)) with e|e
    · rw [max_eq_right e]
      exact plus (equalTwo (by omega) (by omega) w.pos)
    rw [max_eq_left e]
    exact minus (equalTwo (by omega) (by omega) w.neg)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (compat d).1).mp
  exact ⟨minus ((Nat.modEq_zero_iff_dvd.mpr w.left).trans
    (Nat.modEq_zero_iff_dvd.mpr d.left).symm),plus ((Nat.modEq_zero_iff_dvd.mpr w.right).trans
    (Nat.modEq_zero_iff_dvd.mpr d.right).symm)⟩

theorem cofactor (d : Data n F H) (w : Hit n F H p) {y : ℕ} (e : n=p*y) :
    y ≡ 1 [MOD modulus n F H] := by
  have a := aligned d w
  have h := (compat d).2
  have l := w.prime.pos
  have i : 1≤y := by by_contra! k; have := d.big; rw [show y=0 by omega,mul_zero] at e;omega
  symm
  apply (Nat.modEq_iff_dvd' i).mpr
  apply (h.of_dvd_left w.dv).symm.dvd_of_dvd_mul_left
  rw [Nat.mul_sub,mul_one,← e]
  exact (Nat.modEq_iff_dvd' (Nat.le_of_dvd (by have := d.big; omega) w.dv)).mp a

theorem finish (d : Data n F H) (w : Hit n F H p) {s b h J : ℕ}
    (small : n < 2^b) (hh : 0<h) (cover : b ≤ J*h)
    (pack : ∀ j < J, j*h < b → Packet n (modulus n F H) s b h j 1) : n.Prime := by
  obtain ⟨y,e⟩ := w.dv
  have b1 := d.big
  have u := w.prime.one_lt
  have g := cofactor d w e
  by_cases r : y=1
  · rw [e,r,mul_one]; exact w.prime
  have a : 1<y := by by_contra! t;rw [show y=0 by omega,mul_zero] at e;omega
  have l : y<n := by nlinarith
  exact (noDivisor small (compat d).2 hh cover pack a l g ⟨p,e.trans (mul_comm _ _)⟩).elim
end BitRace.DualGate
