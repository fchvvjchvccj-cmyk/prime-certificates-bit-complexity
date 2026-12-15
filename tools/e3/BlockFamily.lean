import tools.e3.BlockStrong

/-! 所有素因子都超过二倍重复次数。对任意固定试除和位长起点仍然有样例。 -/
namespace BitRace.Replay.Composite.Early

open DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
open Finset

theorem factor (hh : 2 ≤ h) (pr : r.Prime) (big : 2^h < r)
    (hp : p.Prime) (pd : p ∣ rep h r) : r ∣ p-1 := by
  have lt : h < r := (Nat.lt_two_pow_self (n:=h)).trans big
  have odd := odd_rep hh lt
  have cp := Nat.Coprime.of_dvd_right pd (Nat.coprime_two_left.mpr odd)
  let x : ZMod p := ↑((2:ℕ)^h)
  have divides (k : ℕ) (e : (2^h)^k ≡ 1 [MOD p]) : orderOf x ∣ k := by
    rw [orderOf_dvd_iff_pow_eq_one]
    unfold x
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff]
    exact e
  have a := divides _ (Nat.ModEq.pow_card_sub_one_eq_one hp (cp.pow_left h))
  have b : orderOf x ∣ r := by
    apply divides
    rw [← pow_mul,← one (by omega) r]
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ (2^h-1)*rep h r+1)).mpr
      (by rw [Nat.add_sub_cancel];exact pd.trans (dvd_mul_left _ _))).symm
  rcases (Nat.dvd_prime pr).mp b with eq|eq
  · have e : 2^h ≡ 1 [MOD p] := by
      have v := pow_orderOf_eq_one x
      rw [eq,pow_one] at v
      unfold x at v
      rwa [← Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff] at v
    have y : rep h r ≡ r [MOD p] := by
      have v := Nat.ModEq.sum (s:=range r) (f:=fun i => ((2:ℕ)^h)^i)
        (g:=fun _ => 1) (n:=p) (fun i _ => by simpa only [one_pow] using e.pow i)
      simpa [rep] using v
    have same := (Nat.prime_dvd_prime_iff_eq hp pr).mp ((y.dvd_iff dvd_rfl).mp pd)
    have : r ∣ 1 := ((index hh pr big).dvd_iff dvd_rfl).mp (same ▸ pd)
    exact (pr.not_dvd_one this).elim
  · rwa [eq] at a

theorem away (hh : 2 ≤ h) (pr : r.Prime) (big : 2^h < r)
    (hp : p.Prime) (pd : p ∣ rep h r) : 2*r < p := by
  have lt : h < r := (Nat.lt_two_pow_self (n:=h)).trans big
  have odd := Nat.coprime_two_left.mp
    (Nat.Coprime.of_dvd_right pd (Nat.coprime_two_left.mpr (odd_rep hh lt)))
  have cp := Nat.coprime_two_left.mpr (pr.odd_of_ne_two (by omega))
  have dv := cp.mul_dvd_of_dvd_of_dvd (by rw [Nat.odd_iff] at odd;omega : 2 ∣ p-1)
    (factor hh pr big hp pd)
  have := Nat.le_of_dvd (by have := hp.one_lt;omega : 0 < p-1) dv
  omega

structure Liar (h r n : ℕ) : Prop where
  big : 131072 ≤ n.size
  odd : Odd n
  comp : ¬ n.Prime
  hit : shape h n
  size : n.size ≤ h*r
  skip : ∀ d, 1 < d → d ≤ 2*r → ¬ d ∣ n
  pass : ∀ u s, n-1=u*2^s → 2^u ≡ 1 [MOD n]

theorem family (hh : 2 ≤ h) (oh : Odd h) (b : ℕ) :
    ∃ r n, b < r ∧ r < n.size ∧ Liar h r n := by
  have pos := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : h ≠ 0)
  have large := Nat.totient_pos.mpr (show 0 < (2^h-1)*h from Nat.mul_pos (by omega) (by omega))
  obtain ⟨r,pr,gt,mod⟩ := Nat.exists_prime_gt_modEq_one (b+2^h+131072) large.ne'
  have gap := (Nat.modEq_iff_dvd' pr.one_lt.le).mp mod.symm
  have lt : h < r := (Nat.lt_two_pow_self (n:=h)).trans (by omega)
  have sz := Nat.lt_size.mpr (low hh lt)
  have hi := Nat.le_mul_of_pos_left (rep h r) (by omega : 0 < 2^h-1)
  have eq := one (by omega : 0 < h) r
  refine ⟨r,rep h r,by omega,sz,by omega,odd_rep hh lt,composite hh lt,
    ⟨_,eq⟩,Nat.size_le.mpr (by omega),?_,fun _ _ => strong hh oh pr (by omega) gap⟩
  intro d lo up dv
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd lo.ne'
  have bound := away hh pr (by omega) hp (pd.trans dv)
  have := Nat.le_of_dvd (by omega : 0 < d) pd
  omega

end BitRace.Replay.Composite.Early
