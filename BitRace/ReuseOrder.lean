import BitRace.CompletePrefix
import BitRace.Replay.ReuseCoverage
import BitRace.Replay.ReuseOneHalf
import BitRace.Replay.ReuseDominance

/-! A direct route from the arithmetic procedure to the continuation.
All actual implementation and cost obligations remain visible. -/
namespace BitRace.ShortOrder.Prefix.Reuse
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Marked.MontGuard BitRace.Dispatch

variable {K M Q : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
  (J : Job e d M S) {auth : ℕ → Bool}

def Implements (auth : ℕ → Bool) : Prop :=
  ∀ n z, reached K M n z → ∃ l,
    (n.Prime → ∃ u, Split n u l ∧ u ≤ 2^(n.size/256) ∧ ∀ q ∈ l, q=2 ∨ auth q = true) ∧
    J.yes n z = (test auth n (decode n ((2^K)^limbs n.size K) (Marked.base z)) l).yes

theorem safe_job (ok : ∀ q, auth q = true → Nat.Prime q)
    (h : Implements J auth) : J.Safe := by
  intro n z live yes
  obtain ⟨_,_,ans⟩ := h n z live
  exact sound ok (ans.symm.trans yes)

theorem covers_job (hm : 131072 ≤ M) (h : Implements J auth) : J.Covers := by
  intro p z hp live strong
  obtain ⟨l,cover,ans⟩ := h p z live
  obtain ⟨u,sp,ub,pr⟩ := cover hp
  have : Fact p.Prime := ⟨hp⟩
  have big := hm.trans live.1
  obtain ⟨pos,lt⟩ := Frame.raw_base (n := p) (by omega) live.2.2.1
  let g := decode p ((2^K)^limbs p.size K) (Marked.base z)
  have nz : (Marked.base z : ZMod p) ≠ 0 := fun eq =>
    Nat.not_dvd_of_pos_of_lt pos lt ((ZMod.natCast_eq_zero_iff _ _).mp eq)
  have pg : 0 < g := Nat.pos_of_ne_zero fun ge =>
    mul_ne_zero nz (scale_ne hp (by omega) K) ((ZMod.val_eq_zero _).mp ge)
  have hg : 2^((p.size+1)/2+p.size/256) < orderOf (g : ZMod p) := by
    rw [show g = ((Marked.base z : ZMod p)*scale K p).val from rfl, ZMod.natCast_zmod_val]
    exact strong
  exact ans.trans (complete hp sp pr ub pg (ZMod.val_lt _) hg)

theorem frozen [Fintype S] {a c : ℕ} (hk : 16384 ≤ K) (hm : 8*K + 2*a ≤ M)
    (hq : 2 ≤ Q) (fits : 236*Q ≤ K)
    (ok : ∀ q, auth q = true → Nat.Prime q) (impl : Implements J auth)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → J.Allow Q p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → J.Allow Q n c) : D3.Frozen :=
  J.frozen hk hm hq fits (covers_job J (by omega) impl) (safe_job J ok impl) e2 e3

end BitRace.ShortOrder.Prefix.Reuse
