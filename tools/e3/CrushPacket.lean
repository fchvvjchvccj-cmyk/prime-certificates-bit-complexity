import tools.e3.CrushEnd
import LatticeFinish

namespace BitRace.Crush
open BitRace.CubicGate.Actual.Parts BitRace.LatticeEnd Finset

/-- 分割位置与次数可独立指定，候选允许多报。 -/
structure PacketA (C P m k b h j A B : ℕ) where
  a : ℕ → ℤ
  c : ℕ → ℤ
  expand : ∀ z : ℤ, polyW m k a C (1+z) = ∑ i ∈ range (m+1), c i*z^i
  divides : ∀ i ≤ m, (P:ℤ)^(m-i) ∣ c i
  height : (∑ i ∈ range (m+1), |a i| * ((2^(b-j*h):ℕ):ℤ)^(k-i)*
    ((2^((j+1)*h):ℕ):ℤ)^(i-k)) < (P:ℤ)^m
  candidates : Finset ℕ
  roots : ∀ x : ℕ, x < 2^b → polyW m k a C x = 0 → x ∈ candidates
  check : ∀ x ∈ candidates, 2^(j*h) ≤ x → x < 2^((j+1)*h) →
    1 < x → x^B ≤ C^A → x ≡ 1 [MOD P] → ¬ x ∣ C

theorem sieve {C P m k b h J A B : ℕ}
    (small : C < 2^b) (cp : C.Coprime P) (hh : 0 < h) (cover : b ≤ J*h)
    (pack : ∀ j < J, j*h < b → (2^(j*h))^B ≤ C^A → PacketA C P m k b h j A B)
    (x : ℕ) (hx : 1 < x) (dv : x ∣ C) (eq : x ≡ 1 [MOD P]) (pos : 0<C) : C^A < x^B := by
  by_contra! weak
  have lt := Nat.le_of_dvd pos dv
  obtain ⟨y,e⟩ := dv
  have hy : 0 < y := Nat.pos_of_ne_zero (by intro t; simp [t] at e; omega)
  obtain ⟨j,jl,jb,low,high,bound,_⟩ := window small e (by omega) hy hh cover
  let w := pack j jl jb ((Nat.pow_le_pow_left low B).trans weak)
  have d := translateW (h:=m) (P:=fun z => polyW m k w.a C z)
    (by simpa only [Nat.cast_one] using w.expand) w.divides eq
  have z := captureW (h:=m) (t:=k) (a:=w.a) cp e high.le bound d w.height
  exact w.check x (w.roots x (lt.trans_lt small) z) low high hx weak eq ⟨y,e⟩
end BitRace.Crush
