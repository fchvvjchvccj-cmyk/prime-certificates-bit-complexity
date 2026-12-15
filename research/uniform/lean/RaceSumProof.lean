import RaceSumJoint

/-! 同一标量范数与区间四次证书组合。使用半开区间，候选为非平凡约数。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}
namespace Tower
variable {p j : ℕ} {K : Type} [Field K]

open Quartic

theorem lift (two : 2≤n) (odd : n%2=1) (f : 3 ∣ n-1) (h : 7^(j+1) ∣ n+1)
    (z : ZMod n) (v : check z j=0) : Aligned n 6 (7^(j+1)) := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  exact evenStep odd ⟨by decide,f,p,hp,d,allFactors odd f h z v hp d⟩ (by decide)

def Row (n M Q i : ℕ) (c : Vec) :=
  fits c M n ∧ height c (Q^i:ℕ) (Q^(i+1):ℕ)≤((Q^i:ℕ):ℤ)^2*(M:ℤ)^2 ∧
    ∀ u : ℕ, Q^i≤u → u<Q^(i+1) → val c u≠0

theorem proof {Q L : ℕ} (two : 2≤n) (odd : n%2=1) (f : 3 ∣ n-1) (h : 7^(j+1) ∣ n+1)
    (z : ZMod n) (v : check z j=0) (hQ : 1<Q) (cap : n≤6*7^(j+1)*Q^L)
    (rows : ∀ i : ℕ, i<L → ∃ c, Row n (6*7^(j+1)) Q i c) : n.Prime := by
  by_contra bad
  obtain ⟨u,hu,lt,dv,_⟩ := shape two (lift two odd f h z v) h
    ((by decide : Nat.Coprime 6 7).pow_right _) bad
  have huq : u<Q^L := Nat.lt_of_mul_lt_mul_left (lt.trans_le cap)
  let i := Nat.log Q u
  have l : Q^i≤u := Nat.pow_log_le_self _ hu.ne'
  have r : u<Q^(i+1) := Nat.lt_pow_succ_log_self hQ u
  obtain ⟨c,f',b,e⟩ := rows i (Nat.log_lt_of_lt_pow hu.ne' huq)
  exact e u l r (vanishes f' (by exact_mod_cast dv) (by positivity) (by positivity)
    (by exact_mod_cast l) (by exact_mod_cast r.le) b)
end Tower
end BitRace.OrbitEnd.Joint.SumGate
