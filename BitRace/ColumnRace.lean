import BitRace.Replay.CoordinateCheck

/-! Both formats can share the same dispatcher with the earlier
fourth-root criterion. Their success and clocks are not inferred
from an uncharged certificate. -/
namespace BitRace.ShortSeeds.Column
open BitRace.Dispatch BitRace.Octant

def Found (n : ℕ) :=
  ∃ (m F : ℕ) (x : Option (Fin m) → ℕ) (E : Fin m → Offset.Ratio.Row (Fin m)) (i j : Fin m),
    check n F x E i j = true ∨ ∃ c, Coordinates.check n F x E c j = true

theorem safe {n : ℕ} (hb : 131072 ≤ n.size) (ok : Found n) : n.Prime := by
  obtain ⟨_,_,_,_,_,_,h | ⟨_,h⟩⟩ := ok
  · exact sound hb h
  · exact Coordinates.sound hb h

variable {S : Type} {K M : ℕ}
    {e : EF.Criterion.MulDigit.Lane K ≃ EF.Criterion.Sweep.Column (EF.Criterion.MulDigit.width K)}
    {hk : 6 ≤ K} {f : Octant.Target K} (B : Trial e hk f M S)

def Certified := ∀ n z, reached K M n z → pick f n z = true → B.yes n z = true → Found n

theorem frozen [Fintype S] {c : ℕ} (large : 16384 ≤ K) (big : 8*K ≤ M)
    (ok : Certified B) (rates : ∀ p : ℕ, p.Prime → M ≤ p.size → B.Ready p)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → B.Due n c) : D3.Frozen :=
  B.frozen large big (fun n z hit sel yes =>
    safe (by have := hit.1;omega) (ok n z hit sel yes)) rates e3

end BitRace.ShortSeeds.Column
