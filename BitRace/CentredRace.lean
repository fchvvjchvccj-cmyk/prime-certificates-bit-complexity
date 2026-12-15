import BitRace.Replay.CentredOrbit
import BitRace.Replay.CentredSize

/-! Use power-class proofs on either side of n together with
the signed digit test. No square-root-size modulus is required. -/
namespace BitRace.Centred
open Polynomial
variable {n L : ℕ}

def Valid (n : ℕ) (T : PowerClass.Plan n) (N D E : ℤ) (B : ℕ) :=
  2 ≤ n ∧ T.Valid ∧ Form n N T.base D E B ∧ Work n T.base D E B

def Found (n : ℕ) := ∃ T N D E B, Valid n T N D E B

theorem sound (hit : Found n) : n.Prime := by
  obtain ⟨T,N,D,E,B,two,ok,fm,job⟩ := hit
  have comp : Compatible n T.base := by
    refine ⟨N,fm.sign,D+T.base*E,?_⟩
    rw [fm.expand]
    ring
  exact prime two fm (from_plan ok comp) job

theorem on_plan (hp : n.Prime) (hb : 65 ≤ n.size) {T : PowerClass.Plan n}
    (valid : T.Valid) (sg : Compatible n T.base) (big : threshold n ≤ T.base) :
    ∃ N D E B, Valid n T N D E B := by
  obtain ⟨N,sign,dv⟩ := sg
  have fp : (0:ℤ) < T.base := by have := (large hb).1;omega
  obtain ⟨D,E,rep,half⟩ := balance fp dv
  exact ⟨N,D,E,base n,hp.two_le,valid,room hb big sign rep half,done hp _ _ _ _⟩

theorem complete (hp : n.Prime) (hb : 65 ≤ n.size) (sg : Compatible n L)
    (hi : threshold n ≤ L) (cop : n.Coprime L) :
    ∃ P N D E B, Valid n (.leaf L (some P)) N D E B := by
  have good : 1 < L := by have := (large hb).1;omega
  obtain ⟨P,pass⟩ := PowerClass.available hp good cop
  exact ⟨P,on_plan hp hb (T := .leaf L (some P)) pass sg hi⟩

theorem exactness (hb : 65 ≤ n.size) : n.Prime ↔ Found n := by
  refine ⟨fun hp => ?_,sound⟩
  have sg : Compatible n (n+1) := by
    refine ⟨-(n:ℤ),by simp,-1,?_⟩
    push_cast
    ring
  obtain ⟨P,h⟩ := complete hp hb sg (large hb).2.1 (by simp)
  exact ⟨.leaf _ (some P),h⟩

open Replay Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

theorem frozen [Fintype S] (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (solve : ∀ n z, live (Brief.keep K) M (Sample.width 0) n z → (T.yes n z = true ↔ Found n))
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (16*p.size^2/25))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 0) n c) : D3.Frozen := by
  apply Brief.frozen T hk hm _ _ limit e3
  · intro n z hit yes
    exact sound ((solve n z hit).mp yes)
  · intro p hp hb z hit
    exact (solve p z hit).mpr ((exactness (by omega)).mp hp)

end BitRace.Centred
