import Mathlib

/-! 按协作版 R0180 的 Restricts 展开定义。仅在每个模数的局部周期至多二时使用。
    不给不同模数的指数附加相容性条件。 -/
namespace BitRace.OrbitEnd
open Finset

def Restriction (n h : ℕ) :=
  1<h ∧ n.Coprime h ∧ ∀ p : ℕ, p.Prime → p ∣ n →
    ∃ i < orderOf (n:ZMod h), p ≡ n^i [MOD h]

def Local (n h : ℕ) := Restriction n h ∧ n^2 ≡ 1 [MOD h]

def weight (n h : ℕ) := h*Nat.gcd h (n-1)

def width (n : ℕ) (S : Finset ℕ) := S.lcm (weight n)

variable {p q n h : ℕ} {S : Finset ℕ}

theorem eitherSide (a : Local n h) (hp : p.Prime) (e : n=p*q) :
    p ≡ 1 [MOD h] ∨ q ≡ 1 [MOD h] := by
  obtain ⟨i,_,hi⟩ := a.1.2.2 p hp ⟨q,e⟩
  have he : n^i ≡ n^(i%2) [MOD h] := by
    calc
      _ = n^(i%2+2*(i/2)) := by rw [Nat.mod_add_div]
      _ ≡ n^(i%2) * 1^(i/2) [MOD h] := by
        rw [pow_add,pow_mul]
        exact (a.2.pow _).mul_left _
      _ = _ := by simp
  have h' := hi.trans he
  rcases (show i%2=0 ∨ i%2=1 by omega) with h0|h1
  · left;simpa [h0] using h'
  right
  have cp := a.1.2.1.of_dvd_left (show p ∣ n from ⟨q,e⟩)
  have hm : p*1 ≡ p*q [MOD h] := by simpa [h1,e] using h'
  exact (Nat.ModEq.cancel_left_of_coprime cp.symm hm).symm

theorem localDivides (a : Local n h) (hp : p.Prime) (hq : 1<q) (e : n=p*q) :
    weight n h ∣ (p-1)*(q-1) := by
  let g := Nat.gcd h (n-1)
  have hn : 1≤n := by rw [e];exact Nat.mul_pos hp.pos (by omega)
  have hg : n ≡ 1 [MOD g] :=
    ((Nat.modEq_iff_dvd' hn).mpr (Nat.gcd_dvd_right _ _)).symm
  have other {x y : ℕ} (hx : x ≡ 1 [MOD h]) (he : n=x*y) (hy : 1<y) : g ∣ y-1 := by
    have hs := (hx.of_dvd (Nat.gcd_dvd_left h (n-1))).mul_right y
    rw [←he,one_mul] at hs
    exact (Nat.modEq_iff_dvd' hy.le).mp (hg.symm.trans hs)
  rcases eitherSide a hp e with h|h
  · exact Nat.mul_dvd_mul ((Nat.modEq_iff_dvd' hp.one_lt.le).mp h.symm) (other h e hq)
  rw [mul_comm]
  exact Nat.mul_dvd_mul ((Nat.modEq_iff_dvd' hq.le).mp h.symm)
    (other h (e.trans (mul_comm _ _)) hp.one_lt)

theorem merged (ok : ∀ h ∈ S, Local n h) (hp : p.Prime) (hq : 1<q) (e : n=p*q) :
    width n S ∣ (p-1)*(q-1) :=
  Finset.lcm_dvd fun h hh => localDivides (ok h hh) hp hq e

theorem obstruction (two : 2≤n) (ok : ∀ h ∈ S, Local n h) (bad : ¬ n.Prime) :
    ∃ p q k : ℕ, 1<p ∧ 1<q ∧ 0<k ∧ n=p*q ∧ n+1=k*width n S+(p+q) := by
  have hp := Nat.minFac_prime (show n≠1 by omega)
  obtain ⟨q,e⟩ := Nat.minFac_dvd n
  have hq : 1<q := by
    by_contra! le
    rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
    · simp at e;omega
    · rw [mul_one] at e;exact bad (e.symm ▸ hp)
  obtain ⟨k,hk⟩ := merged ok hp hq e
  have hl := hp.one_lt
  have hpos : 0<(n.minFac-1)*(q-1) := Nat.mul_pos (by omega) (by omega)
  have hk' : 0<k := Nat.pos_of_mul_pos_left (hk ▸ hpos : 0<width n S*k)
  refine ⟨_,_,k,hl,hq,hk',e,?_⟩
  rw [mul_comm k,←hk]
  have hx := Nat.sub_add_cancel hl.le
  have hy := Nat.sub_add_cancel hq.le
  nlinarith [congrArg₂ Nat.mul hx hy]

end BitRace.OrbitEnd
