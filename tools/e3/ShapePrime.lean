import tools.e3.StrideFrozen

/-! 等距数为素数时，每个整除 hr 的素因子都等于 r。 -/
namespace BitRace.Replay.Composite.ShapeTest

open Stride Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch
open Finset

theorem restriction (hh : 0 < h) (hr : 1 < r) (hp : (rep h r).Prime)
    (pr : p.Prime) (dv : p ∣ h*r) : p = r := by
  obtain ⟨d,hd⟩ := dv
  have pos := Nat.mul_pos hh (show 0 < r by omega)
  have pd : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ pos : 0 < p*d)
  have le : d ≤ h*(r-1) := by
    have lo := Nat.mul_le_mul_right d pr.two_le
    rw [← hd] at lo
    have hi := Nat.mul_le_mul_left h (show 2 ≤ r from hr)
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have high : 2^d ≤ rep h r := by
    apply (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) le).trans
    rw [pow_mul]
    exact single_le_sum (f:=fun i => ((2:ℕ)^h)^i) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (by omega : r-1 < r))
  have divides := Nat.pow_sub_one_dvd_pow_sub_one 2
    (show d ∣ h*r from hd.symm ▸ dvd_mul_left _ _)
  rw [← one hh r,Nat.add_sub_cancel] at divides
  have gt := one_lt_pow₀ (by decide : 1 < (2:ℕ)) pd.ne'
  have cp := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2^d-1) (by omega))).symm
  have rem := Nat.mod_eq_zero_of_dvd (cp.dvd_of_dvd_mul_right divides)
  rw [Nat.pow_sub_one_mod_pow_sub_one] at rem
  have dh : d ∣ h := Nat.dvd_of_mod_eq_zero (by
    by_contra ne
    have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) ne
    omega)
  obtain ⟨k,hk⟩ := dh
  have eq : p=k*r := by
    apply Nat.eq_of_mul_eq_mul_left pd
    rw [mul_comm d p,← hd,hk,mul_assoc]
  have rd : r ∣ p := eq.symm ▸ dvd_mul_left _ _
  exact ((Nat.dvd_prime pr).mp rd).resolve_left (by omega) |>.symm

theorem necessary (hh : 0 < h) (hr : 1 < r) (hp : (rep h r).Prime) :
    r.Prime ∧ ∃ a : ℕ, h = r^a := by
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd hr.ne'
  have eq := restriction hh hr hp pr (dv.trans (dvd_mul_left r h))
  refine ⟨eq ▸ pr,_,Nat.eq_prime_pow_of_unique_prime_dvd hh.ne' ?_⟩
  exact fun a e => restriction hh hr hp a (e.trans (dvd_mul_right h r))

end BitRace.Replay.Composite.ShapeTest
