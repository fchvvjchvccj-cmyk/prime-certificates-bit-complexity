import RaceGaussClock
import LatticeFinish

/-! 约化环的单位群可为直积。降阶允许不同素数使用不同的见证。 -/
namespace BitRace.Hex
open Finset
variable {G : Type} [CommGroup G] {n M q j : ℕ}

theorem collective {I : Type} [Fintype I] (Y : I → G)
    (top : ∀ i, Y i^M=1)
    (drop : ∀ l : ℕ, l.Prime → l ∣ M → ∃ i, Y i^(M/l)≠1)
    (m : 0<M) : univ.lcm (fun i => orderOf (Y i))=M := by
  let D := univ.lcm (fun i => orderOf (Y i))
  have d : D ∣ M := lcm_dvd fun i _ => orderOf_dvd_of_pow_eq_one (top i)
  have p := Nat.pos_of_dvd_of_pos d m
  by_contra bad
  have u : M/D≠1 := by
    intro e;have a := Nat.mul_div_cancel' d;rw [e,mul_one] at a;exact bad a
  obtain ⟨l,pr,v⟩ := Nat.exists_prime_and_dvd u
  rw [Nat.dvd_div_iff_mul_dvd d,mul_comm] at v
  obtain ⟨i,ne⟩ := drop l pr ((dvd_mul_right ..).trans v)
  apply ne
  have h : orderOf (Y i) ∣ D := dvd_lcm (mem_univ i)
  exact orderOf_dvd_iff_pow_eq_one.mp (h.trans (Nat.dvd_div_of_mul_dvd v))

theorem advance (σ : G →* G) (x : G) (h : x^n=σ x) (j : ℕ) :
    (σ : G → G)^[j] x=x^(n^j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply',ih,map_pow,←h,←pow_mul,pow_succ']

theorem aligned {I : Type} [Fintype I] (Y : I → G) (σ : G →* G)
    (top : ∀ i, Y i^M=1)
    (drop : ∀ l : ℕ, l.Prime → l ∣ M → ∃ i, Y i^(M/l)≠1)
    (m : 0<M) (test : ∀ i, Y i^n=σ (Y i))
    (fr : ∀ i, Y i^q=(σ : G → G)^[j] (Y i)) :
    q ≡ n^j [MOD M] := by
  have a (i : I) := pow_eq_pow_iff_modEq.mp ((fr i).trans (advance σ _ (test i) j))
  rw [←collective Y top drop m]
  rcases le_total q (n^j) with h|h
  · exact (Nat.modEq_iff_dvd' h).mpr (lcm_dvd fun i _ => (Nat.modEq_iff_dvd' h).mp (a i))
  · exact ((Nat.modEq_iff_dvd' h).mpr
      (lcm_dvd fun i _ => (Nat.modEq_iff_dvd' h).mp (a i).symm)).symm

def InSix (n M x : ℕ) := ∃ j : ℕ, j<6 ∧ x ≡ n^j [MOD M]

theorem all (pos : 1<n) (period : n^6 ≡ 1 [MOD M])
    (localQ : ∀ q : ℕ, q.Prime → q ∣ n → InSix n M q)
    (x : ℕ) (d : x ∣ n) : InSix n M x := by
  induction x using Nat.recOnMul with
  | zero => simp at d;omega
  | one => exact ⟨0,by decide,by rw [pow_zero]⟩
  | prime p pr => exact localQ p pr d
  | mul a b u v =>
    obtain ⟨i,r,h⟩ := u ((dvd_mul_right ..).trans d)
    obtain ⟨k,s,g⟩ := v ((dvd_mul_left ..).trans d)
    have t := h.mul g
    rw [←pow_add] at t
    by_cases l : i+k<6
    · exact ⟨_,l,t⟩
    refine ⟨i+k-6,by omega,t.trans ?_⟩
    have e := period.mul_right (n^(i+k-6))
    rwa [←pow_add,show 6+(i+k-6)=i+k by omega,one_mul] at e

open LatticeEnd in
theorem finish {s b h J : ℕ} (small : n<2^b) (cp : n.Coprime M)
    (hh : 0<h) (cover : b≤J*h)
    (pack : ∀ i : ℕ, i<6 → ∀ j<J, j*h<b → Packet n M s b h j (n^i%M))
    (pos : 1<n) (wit : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ InSix n M p) : n.Prime := by
  obtain ⟨p,hp,d,i,r,u⟩ := wit
  rcases (Nat.le_of_dvd (by omega : 0<n) d).eq_or_lt with e|l
  · exact e ▸ hp
  exact (noDivisor small cp hh cover (pack i r) hp.one_lt l
    (u.trans (Nat.mod_modEq ..).symm) d).elim

end BitRace.Hex
