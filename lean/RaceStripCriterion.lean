import RaceStripScan

/-! 两侧同余使合数总有一个模 FG 余一的真因子。
    也可只给出一个共同的前驱模数，或用其他方法交付同一性质。 -/
namespace BitRace.PlusTrace.EuclidStrip
open BitRace.PlusTrace.Cross Band
variable {n L F G u : ℕ}

def Divisor (L n : ℕ) := ∃ A B : ℕ, 1<A ∧ 1<B ∧ n=A*B ∧ L ∣ A-1

theorem exclude (hl : 0<L) (hw : n<L^3) (h : sieve L n=false) :
    ¬Divisor L n := by
  rintro ⟨A,B,ha,hb,hn,hd⟩
  exact Bool.false_ne_true (h.symm.trans (caughtDivisor hn hw hd ha hb hl))

theorem criterion (hl : 0<L) (hw : n<L^3) (force : ¬ n.Prime → Divisor L n) :
    sieve L n=false ↔ n.Prime :=
  ⟨fun hs => Classical.byContradiction fun hc => exclude hl hw hs (force hc),fun hp => clear hp⟩

theorem joint (hf : 4 ≤ F) (hg : 0<G) (co : G.Coprime F)
    (hn : n+1=F*u) (ho : Odd n) (hl : LeftRule n G) (hr : RightRule n F)
    (hw : n<(F*G)^3) : sieve (F*G) n=false ↔ n.Prime := by
  apply criterion (by positivity) hw
  intro hc
  have hu : 0<u := Nat.pos_of_mul_pos_left (by omega : 0<F*u)
  have h₁ : 1 < n := by have := Nat.le_mul_of_pos_right F hu;omega
  let d := n.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hv : d ∣ n := Nat.minFac_dvd _
  have hs : d^2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  have h₂ : 2 < d := lt_of_le_of_ne hd.two_le (by intro heq;exact ho.not_two_dvd_nat (heq.symm ▸ hv))
  obtain ⟨e,he⟩ := hv
  have h₃ : 1 < e := by
    by_contra! hle
    have := Nat.mul_le_mul_left d hle
    nlinarith
  obtain ⟨x,y,hx,hy,heq⟩ := split hn hd.one_lt h₃ he (hr d hd h₂ ⟨e,he⟩)
  have ht := inheritLeft (by omega : 0<n) hl (F*x+1) ⟨_,heq⟩
  have hk := (Nat.modEq_iff_dvd' (by omega : 1 ≤ F*x+1)).mp ht
  have ha : 1<F*x+1 := by have := Nat.le_mul_of_pos_right F hx;omega
  have hb : 1<F*y-1 := by have := Nat.le_mul_of_pos_right F hy;omega
  exact ⟨_,_,ha,hb,heq,co.symm.mul_dvd_of_dvd_of_dvd (by simp) hk⟩

theorem minus (hn : 1<n) (hl : 0<L) (rule : LeftRule n L)
    (hw : n<L^3) : sieve L n=false ↔ n.Prime := by
  apply criterion hl hw
  intro hc
  obtain ⟨d,hdn,hd₀,hd'⟩ := Nat.exists_dvd_of_not_prime2 hn hc
  have hd : 1<d := by omega
  have h := inheritLeft (by omega : 0<n) rule d hdn
  obtain ⟨e,he⟩ := hdn
  have he' : 1<e := by
    by_contra! hle
    have := Nat.mul_le_mul_left d hle
    nlinarith
  exact ⟨d,e,hd,he',he,(Nat.modEq_iff_dvd' hd.le).mp h⟩

end BitRace.PlusTrace.EuclidStrip
