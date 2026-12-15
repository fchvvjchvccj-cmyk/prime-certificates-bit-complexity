import RaceTwistResidue

/-! 同一个素因子的三次轨道和双侧信息。交换因子仍只有三个可能余类。 -/
namespace BitRace.OrbitEnd.Joint.SumGate.Twist
open Quartic
variable {p n d F H M Q L r : ℕ}

def Orbit (n d p : ℕ) := p ≡ 1 [MOD d] ∨ p ≡ n [MOD d] ∨ p ≡ n^2 [MOD d]

theorem flip {q : ℕ} (cyc : n^3 ≡ 1 [MOD d]) (co : d.Coprime n)
    (e : n=p*q) (o : Orbit n d p) : Orbit n d q := by
  have cp : d.Coprime p := co.of_dvd_right ⟨q,e⟩
  have h : p*q ≡ n [MOD d] := by rw [e]
  rcases o with a|a|a
  · right;left
    simpa using (a.mul_right q).symm.trans h
  · left
    apply Nat.ModEq.cancel_left_of_coprime cp
    rw [mul_one]
    exact h.trans a.symm
  · right;right
    apply Nat.ModEq.cancel_left_of_coprime cp
    have h4 := cyc.mul_right n
    rw [one_mul,show n^3*n=n^2*n^2 by ring] at h4
    exact h.trans (h4.symm.trans (a.mul_right _).symm)

theorem combine (two : 2≤n) (div : F ∣ n-1) (dv : H ∣ n+1)
    (cp : F.Coprime H) (cd : (F*H).Coprime d)
    (cyc : n^3 ≡ 1 [MOD d]) (co : d.Coprime n)
    (hp : p.Prime) (hd : p ∣ n) (hf : F ∣ p-1) (hs : H ∣ p-1 ∨ H ∣ p+1)
    (o : Orbit n d p)
    (avoid : ∀ i : ℕ, (i=1 ∨ i=n ∨ i=n^2) → ∀ x : ℕ, 1<x → x<n → x ∣ n →
      ¬ x ≡ (Nat.chineseRemainder cd 1 i).val [MOD F*H*d]) : n.Prime := by
  by_contra bad
  have join (x : ℕ) (lo : 1<x) (hi : x<n) (dx : x ∣ n) (f : F ∣ x-1)
      (g : H ∣ x-1) (y : Orbit n d x) : False := by
    have left := ((Nat.modEq_iff_dvd' lo.le).mpr (cp.mul_dvd_of_dvd_of_dvd f g)).symm
    have pick (i : ℕ) (oi : i=1 ∨ i=n ∨ i=n^2) (xi : x ≡ i [MOD d]) : False := by
      have pair := (Nat.chineseRemainder cd 1 i).property
      exact avoid i oi x lo hi dx ((Nat.modEq_and_modEq_iff_modEq_mul cd).mp
        ⟨left.trans pair.1.symm,xi.trans pair.2.symm⟩)
    rcases y with l|l|l
    · exact pick 1 (.inl rfl) l
    · exact pick n (.inr (.inl rfl)) l
    · exact pick (n^2) (.inr (.inr rfl)) l
  obtain ⟨q,e⟩ := hd
  have hq : 1<q := by
    by_contra! le
    rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
    · simp at e;omega
    · rw [mul_one] at e;exact bad (e.symm ▸ hp)
  have hqf : F ∣ q-1 := by
    have h : p ≡ 1 [MOD F] := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hf).symm
    have he : n ≡ q [MOD F] := by simpa [←e] using h.mul_right q
    exact (Nat.modEq_iff_dvd' hq.le).mp (((Nat.modEq_iff_dvd' (by omega : 1≤n)).mpr div).trans he)
  rw [e] at dv
  rcases orient hp.one_lt hq dv hs with ⟨a,b⟩|⟨a,b⟩
  · exact join p hp.one_lt (by rw [e];nlinarith [hp.one_lt]) ⟨q,e⟩ hf a o
  · exact join q hq (by rw [e];nlinarith [hp.one_lt]) ⟨p,e.trans (Nat.mul_comm ..)⟩
      hqf a (flip cyc co e o)

theorem bands (hr : 0<r) (rm : r<M) (cp : r.Coprime M) (q : 1<Q) (cap : n≤M*Q^L)
    (zero : 1<r → r<n → ¬r ∣ n)
    (rows : ∀ i : ℕ, i<L → ∃ c, fitsAt c M r n ∧
      height c (Q^i:ℕ) (Q^(i+1):ℕ)≤((Q^i:ℕ):ℤ)^2*(M:ℤ)^2 ∧
      ∀ u : ℕ, Q^i≤u → u<Q^(i+1) → val c u≠0)
    (x : ℕ) (lo : 1<x) (hi : x<n) (dx : x ∣ n) (eq : x ≡ r [MOD M]) : False := by
  let u := x/M
  have e : r+M*u=x := by
    have em : x%M=r := Eq.trans eq (Nat.mod_eq_of_lt rm)
    simpa [em,u] using Nat.mod_add_div x M
  by_cases hu : u=0
  · rw [hu,mul_zero,add_zero] at e
    exact zero (by omega) (by omega) (by rwa [e])
  have bound : u<Q^L := Nat.lt_of_mul_lt_mul_left (by omega : M*u<M*Q^L)
  obtain ⟨c,h,t,exit⟩ := rows (Nat.log Q u) (Nat.log_lt_of_lt_pow hu bound)
  have l := Nat.pow_log_le_self Q hu
  have b := Nat.lt_pow_succ_log_self q u
  apply exit u l b
  have dc : r+M*u ∣ n := e.symm ▸ dx
  exact capture h (Int.isCoprime_iff_nat_coprime.mpr (by simpa using cp))
    (by exact_mod_cast dc) (by positivity) (by exact_mod_cast hr.trans rm)
    (by positivity) (by exact_mod_cast l) (by exact_mod_cast b.le) t

end BitRace.OrbitEnd.Joint.SumGate.Twist
