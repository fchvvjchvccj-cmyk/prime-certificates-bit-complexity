import tools.e3.ProbeSplit

namespace BitRace.Probe
open Signed

/-- 局部阶整除 Pp 且含 P 时，仅剩两个候选。 -/
theorem ordinal {P p o : ℕ} (pos : 0<P) (pr : p.Prime) (d : P ∣ o)
    (top : o ∣ P*p) (hit : ¬o ∣ P) : o=P*p := by
  obtain ⟨e,he⟩ := d
  rw [he] at top
  rcases (Nat.dvd_prime pr).mp ((Nat.mul_dvd_mul_iff_left pos).mp top) with h|h
  · rw [he,h,mul_one] at hit
    exact (hit dvd_rfl).elim
  rwa [h] at he

/-- p 在 M 中出现任意多次时，投影仍能保留最后一份 p 阶。 -/
theorem liftOrder {a p n : ℕ} (pr : p.Prime) (pow : a ∣ n)
    (miss : ¬a ∣ n/p) (dv : p ∣ n) :
    ∀ k : ℕ, p^k ∣ n → p^k ∣ a := by
  obtain ⟨b,hb⟩ := pow
  have nb : ¬p ∣ b := by
    intro h
    apply miss
    rw [Nat.dvd_div_iff_mul_dvd dv,hb,mul_comm p]
    exact Nat.mul_dvd_mul_left _ h
  intro k d
  rw [hb] at d
  exact ((pr.coprime_iff_not_dvd.mpr nb).pow_left k).dvd_of_dvd_mul_right d

theorem signedGate {j n Q p h a T : ℕ} {s : ℤ}
    (big : 1<n) (odd : Odd n) (pb : 1<p) (op : Odd p)
    (sg : s*s=1) (main : (n:ℤ)=(2^j:ℕ)*(p*Q:ℕ)+s)
    (shape : 2^j ∣ p-1 ∨ 2^j ∣ p+1) (four : 4*a=2^j)
    (ht : 2^j ∣ 4*h) (aux : D (T:ZMod p) h=0) (cp : Clear (2^j) p)
    (hit : D (T:ZMod n) (Q*(a*p))=0) (nz : D (T:ZMod n) (Q*a)≠0)
    (cn : Clear (2^j*p) n) : n.Prime := by
  obtain ⟨co,hn⟩ := input (P:=2^j) sg main
  exact sound big odd pb op co hn shape four ht aux cp hit nz cn
end BitRace.Probe
