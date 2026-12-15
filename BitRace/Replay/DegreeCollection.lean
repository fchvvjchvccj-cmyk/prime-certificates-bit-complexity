import BitRace.Replay.DegreeBalance
import BitRace.Replay.DegreeProduct

/-! Combine incomplete gcd outputs without requiring any
particular output to suffice by itself. -/
namespace BitRace.PowerClass.Degree
open Finset Polynomial
variable {n h p m : ℕ} {F : Piece n}

def Collection (n h : ℕ) (m : ℕ) (data : Fin m → Piece n) :=
  (∀ i, (data i).Product h) ∧
    Nat.gcd (univ.gcd (fun i => (data i).left.natDegree)) h.totient ∣ period n h

theorem Collection.sound [NeZero h] [IsCyclic (ZMod h)ˣ] {data : Fin m → Piece n}
    (hi : 1 < h) (u : n.Coprime h) (ok : Collection n h m data) : Restricts n h := by
  refine ⟨hi,u,?_⟩
  intro p hp dv
  have cp := u.of_dvd_left dv
  apply force u cp
  apply dvd_trans _ ok.2
  apply Nat.dvd_gcd _ ((returns (by omega) cp).mpr (Nat.ModEq.pow_totient cp))
  apply Finset.dvd_gcd
  intro i _
  obtain ⟨l,_,eq⟩ := ok.1 i
  exact projection u l ⟨(data i).right,eq.symm⟩ hp dv

theorem zero_test [Fact n.Prime]  (W : (ZMod n)[X])
    (stop : Nat.gcd (gcd (cyclotomic h (ZMod n)) W).natDegree h.totient ∣ period n h) :
    ∃ F : Piece n, F.Pass h ∧ F.left=gcd (cyclotomic h (ZMod n)) W := by
  let f := cyclotomic h (ZMod n)
  let g := gcd f W
  have nz : g ≠ 0 := ne_zero_of_dvd_ne_zero (cyclotomic_ne_zero h (ZMod n)) (gcd_dvd_left f W)
  have m : g.Monic := (normalize_eq_self_iff_monic nz).mp (_root_.normalize_gcd _ _)
  obtain ⟨R,r⟩ := gcd_dvd_left f W
  have mon : (g*R).Monic := by rw [show g*R=f from r.symm];exact cyclotomic.monic _ _
  exact ⟨⟨g,R⟩,⟨⟨m,m.of_mul_monic_left mon,r.symm⟩,stop⟩,rfl⟩

end BitRace.PowerClass.Degree
