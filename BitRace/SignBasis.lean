import BitRace.Replay.SignJoin

/-! Any number of checked sign rows can share the same norm stock.
The original graph and the two ways of excluding small divisors
remain available. -/
namespace BitRace.PowerClass.Sign.Bank
open Scalar
variable {n t r h : ℕ} {A : Rows r}

def Found (n t : ℕ) := Odd n ∧ 2 ≤ n ∧
  ∃ m : ℕ, ∃ S : Stock m, ∃ G : Network m, Paid n S ∧ G.Valid n t S ∧ End n G.base

theorem sound (hit : Found n t) : n.Prime := by
  obtain ⟨odd,two,m,S,G,pay,ok,finish⟩ := hit
  have all := Network.sound odd pay ok
  rcases finish with ⟨hi,clear⟩|⟨N,D,E,B,fm,job⟩
  · exact exclude two hi all clear
  have sg : Centred.Compatible n G.base := by
    refine ⟨N,fm.sign,D+G.base*E,?_⟩
    rw [fm.expand]
    ring
  apply Centred.prime two fm _ job
  exact fun _ pp dvd => Centred.usable sg (all.2.2 _ pp dvd)

theorem previous (hit : Sign.Found n t) : Found n t := by
  obtain ⟨odd,two,g,ok,e⟩ := hit
  exact ⟨odd,two,0,⟨Fin.elim0,Fin.elim0⟩,.old g,fun i => Fin.elim0 i,ok,e⟩

theorem one_table (hp : n.Prime) (odd : Odd n) (v : A.Valid n h) (done' : End n h) (t : ℕ) :
    Found n t := by
  obtain ⟨w,ok⟩ := v.available hp
  let S : Stock r := ⟨A.d,w⟩
  let job (i : Fin r) : Recipe r := ⟨{i},1,1⟩
  have charge (i : Fin r) : Claims n S (job i) (A.d i) := by simp [Claims,S,job]
  exact ⟨odd,hp.two_le,r,S,.basis h r A job,ok,⟨v,charge⟩,done'⟩

theorem supply (hp : n.Prime) (hb : 131072 ≤ n.size) (ok : Ready n t) : Found n t :=
  previous (Sign.supply hp hb ok)

open Replay Focus Scalar Scalar.Triangular EF.Criterion EF.Criterion.MulDigit
  EF.Criterion.Mont EF.Criterion.Sweep
variable {K M a c : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (T : Engine e d (Brief.keep K) M (Sample.width 1) S)

theorem frozen [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (reliable : ∀ n z, Active K M n z → T.yes n z = true → Bank.Found n (seed K n z))
    (service : ∀ p : ℕ, p.Prime → M ≤ p.size →
      ∀ z, Active K M p z → Ready p (seed K p z) → T.yes p z = true)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee 1) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 1) n c) : D3.Frozen := by
  apply Sample.frozen T (by decide) (by decide) (show 0 ≤ 18 by decide) hk hm _ _ e2 e3
  · exact fun n z hit yes => Bank.sound (reliable n z hit yes)
  · exact fun p hp hi => Triangular.good T hp (by omega) hi (service p hp hi)

theorem solve [Fintype S] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (answer : ∀ n z, Active K M n z → (T.yes n z = true ↔ Bank.Found n (seed K n z)))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee 1) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee 1) n c) : D3.Frozen := by
  apply Bank.frozen T hk hm (fun n z hit => (answer n z hit).mp) _ e2 e3
  exact fun p hp hi z hit ready' => (answer p z hit).mpr (Bank.supply hp (by omega) ready')

end BitRace.PowerClass.Sign.Bank
