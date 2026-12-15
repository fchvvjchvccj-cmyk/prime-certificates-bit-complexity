import LatticeTree
import LatticeSeven
import CubicGate

/-! 三个方向只需要一个共同素因子。根集可含无关整数。 -/
namespace BitRace.LatticeEnd
open BitRace.CubicGate BitRace.CubicGate.Actual.Parts Finset

def weightSum (a : ℕ → ℤ) (s U V : ℕ) :=
  ∑ i ∈ range (2*s+1), |a i| * (V:ℤ)^(s-i)*(U:ℤ)^(i-s)

structure Packet (n F s b h j r : ℕ) where
  a : ℕ → ℤ
  c : ℕ → ℤ
  expand : ∀ z : ℤ, polyW (2*s) s a n ((r:ℤ)+z) = ∑ i ∈ range (2*s+1), c i*z^i
  divides : ∀ i ≤ 2*s, (F:ℤ)^(2*s-i) ∣ c i
  height : weightSum a s (2^((j+1)*h)) (2^(b-j*h)) < (F:ℤ)^(2*s)
  candidates : Finset ℕ
  roots : ∀ x : ℕ, x < 2^b → polyW (2*s) s a n x = 0 → x ∈ candidates
  check : ∀ x ∈ candidates, 2^(j*h) ≤ x → x < 2^((j+1)*h) →
    1 < x → x < n → x ≡ r [MOD F] → ¬ x ∣ n

theorem noDivisor {n F s b h J r : ℕ}
    (small : n < 2^b) (cp : n.Coprime F) (hh : 0 < h) (cover : b ≤ J*h)
    (pack : ∀ j < J, j*h < b → Packet n F s b h j r)
    {x : ℕ} (hx : 1 < x) (lt : x < n) (eq : x ≡ r [MOD F]) : ¬ x ∣ n := by
  intro dv
  obtain ⟨y,e⟩ := dv
  have hy : 0 < y := Nat.pos_of_ne_zero (by intro h; simp [h] at e; omega)
  obtain ⟨j,jl,jb,low,high,bound,_⟩ := window small e (by omega) hy hh cover
  let w := pack j jl jb
  have d := translateW (h:=2*s) (P:=fun z => polyW (2*s) s w.a n z) w.expand w.divides eq
  have z := captureW (h:=2*s) (t:=s) (a:=w.a) cp e high.le bound d w.height
  exact w.check x (w.roots x (lt.trans small) z) low high hx lt eq ⟨y,e⟩

theorem singlePrime {n F s b h J : ℕ}
    (small : n < 2^b) (cp : n.Coprime F) (hh : 0 < h) (cover : b ≤ J*h)
    (pack : ∀ r ∈ ({1,n,n^2} : Finset ℕ), ∀ j < J, j*h < b → Packet n F s b h j r)
    (pos : 0 < n) (wit : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ orbit n F p) : n.Prime := by
  obtain ⟨p,hp,dv,orb⟩ := wit
  have hn := Nat.le_of_dvd pos dv
  rcases hn.eq_or_lt with e | lt
  · exact e ▸ hp
  have ex (r : ℕ) (hr : r ∈ ({1,n,n^2} : Finset ℕ)) (he : p ≡ r [MOD F]) :=
    noDivisor small cp hh cover (pack r hr) hp.one_lt lt he dv
  rcases orb with a | a | a
  · exact (ex 1 (by simp) a).elim
  · exact (ex n (by simp) a).elim
  · exact (ex (n^2) (by simp) a).elim

end BitRace.LatticeEnd
