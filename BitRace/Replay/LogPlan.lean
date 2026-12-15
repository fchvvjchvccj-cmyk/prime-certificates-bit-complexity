import BitRace.Replay.LogPrice

/-! 实际双栈抽样器与母题重放接口。树只在证明中存在，表的起始地址与后继对所有整数固定。 -/

namespace BitRace.Focus.Sample
open Replay EF.Criterion.Sweep

open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont
variable {C K M : ℕ} {F : Rewrite K} {S : Type}
  {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
  (T : Engine e d F M (width C) S)

theorem observed (hk : 16384 ≤ K) (hm : 8*K ≤ M) (cap : Fits F M (width C)) (n : ℕ) :
    Draw (table C T.program (.inl .boot)) (.inl .input) n.bits [] [] (width C n.size)
      (fee C n.size) (T.work n) (T.answer n) :=
  all C n (T.run_core hk hm cap n)

noncomputable def plan (hk : 16384 ≤ K) (hm : 8*K ≤ M) (cap : Fits F M (width C)) :
    Plan (PC C ⊕ Engine.Addr K M S) where
  K := table C T.program (.inl .boot)
  start := .inl .input
  tree n := (observed T hk hm cap n).choose
  runs n := (observed T hk hm cap n).choose_spec.1

theorem schedule (hk : 16384 ≤ K) (hm : 8*K ≤ M) (cap : Fits F M (width C)) :
    T.Timed (fee C) (plan T hk hm cap) where
  leaf n := (observed T hk hm cap n).choose_spec.2.1
  time n z h := ((observed T hk hm cap n).choose_spec.2.2 z h).1
  accepts n z h := ((observed T hk hm cap n).choose_spec.2.2 z h).2

theorem frozen [Fintype S] {a c : ℕ}
    (hc : C ≤ 32) (lo : 0 < C) (hf : F.need ≤ 18) (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (safe : T.Safe)
    (rate : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Good p (2*p.size))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (fee C) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (fee C) n c) :
    D3.Frozen :=
  have cap := fits hc lo (by omega : 131072 ≤ M) hf
  (schedule T hk hm cap).frozen (by omega) (lengths hc) cap (rent hc hk hm) safe rate e2 e3

end BitRace.Focus.Sample
