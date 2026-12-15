import BitRace.Replay.ScoutBill
import BitRace.Replay.DrawPort

/-! 从真实抽样到整机接口。只有未被结构筛截住的输入仍需要原后端的逐字费用。 -/

namespace BitRace.Focus.Scout
open Replay EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Marked.MontGuard
variable {K n N x b M p : ℕ} {z : Bits} {Q S : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    {F : Rewrite K} {w : ℕ → ℕ}

variable (D : Scout e d M Q) (T : Engine e d F M w S)
open Dispatch

variable {A : Type} {fee : ℕ → ℕ} (U : Sample.Source A w fee)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (cap : Fits F M w)

noncomputable def plan (hk : 16384 ≤ K) (hm : 8*K ≤ M) (cap : Fits F M w) :
    Plan (A ⊕ Addr K M Q S) :=
  U.wire (D.run_core T hk hm cap)

theorem book : Ledger (D.plan T U hk hm cap) w (D.cost T fee) (D.answer T) :=
  U.book (D.run_core T hk hm cap)

include U hk hm cap in
theorem frozen [Fintype Q] [Fintype A] [Fintype S] {a c : ℕ}
    (sizes : Engine.Lengths w) (rent : Engine.Fixed K M w fee)
    (safe : T.Safe)
    (rate : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Good p (2*p.size))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due fee p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → D.kill n=false → T.Due fee n c) :
    D3.Frozen :=
  (D.book T U hk hm cap).frozen (by omega : 1≤M) sizes (fun _ h => (cap _ h).2)
    (D.safe T safe) (D.base T) (D.quality T rate)
    (fun p hp big => D.due T rent big (fun _ => e2 p hp big))
    (fun n hn big => D.due T rent big (e3 n hn big))

theorem live_time (miss : D.kill n=false) (reach : live F M w n z) :
    ((D.plan T U hk hm cap).tree n).time z =
      fee n.size+Engine.pack K n.size (w n.size)+T.steps n (F.word n z) := by
  rw [(D.book T U hk hm cap).time n z reach.2.2.1,cost,(D.missed T miss z).2,
    T.exact_work reach.1 reach.2.1 reach.2.2.1,Engine.used,reach.2.2.2]
  simp [add_assoc]

theorem stopped (big : M ≤ n.size) (ho : Odd n) (hit : D.kill n=true)
    (len : z.length=w n.size) :
    let R := (D.plan T U hk hm cap).tree n
    R.accept z=false ∧ R.time z=fee n.size+6*n.size+3+
      Frame.cost K n (Marked.base z)+trip K n.size := by
  have bill := D.book T U hk hm cap
  obtain ⟨no,eq⟩ := D.short T big ho hit z
  refine ⟨(bill.accepts n z len).trans no,(bill.time n z len).trans ?_⟩
  rw [cost,eq]
  omega

end BitRace.Focus.Scout
