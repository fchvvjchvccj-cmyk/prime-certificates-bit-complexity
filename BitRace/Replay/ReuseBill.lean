import BitRace.Replay.ReuseFirst
import BitRace.Replay.TripleCredit

/-! 首次消去的全宽写回障碍。无需假定每个素数都有快速可得的因子表。
    制证下界甚至不假定所有大阶字都通过。 -/

namespace BitRace.ShortOrder.Prefix.Reuse

open Replay Dispatch EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep
open Marked.MontGuard Triples

def current (K p : ℕ) (z : Bits) :=
  decode p ((2^K)^limbs p.size K) (Marked.base z)

variable {K M p C : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (J : Job e d M S) {z : Bits}

/-- 仅对实际通过的素数字要求实现假设。表、认证器和链可以随字改变。
    丢弃前 b/13 个动作的费用，也不收费取因子、认证、读取与搬运。 -/
def Writes : Prop := ∀ p z, Nat.Prime p → reached K M p z → J.yes p z = true →
  ∃ auth l, (test auth p (current K p z) l).yes = true ∧
    ∀ q, l.head? = some q → First p (current K p z) q (test auth p (current K p z) l) →
      ∃ v, Ordinary p (current K p z) q v ∧ (v.length-1-p.size/13)*p.size ≤ J.steps p z

theorem wins_slow (hb : 131072 ≤ p.size) (hc : C ≤ p.size) (hp : p.Prime)
    (w : Writes J) (reach : reached K M p z) (strong : great K p z) (yes : J.yes p z = true) :
    CM.U p.size+C < J.steps p z ∧ CM.V p.size+C < J.steps p z ∧ 15*p.size^2 < 23*J.steps p z := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨auth,l,pass,build⟩ := w p z hp reach yes
  obtain ⟨q,hq,fst⟩ := first_of_yes (Mont.big (by omega)) pass
  obtain ⟨v,steps,cost⟩ := build q hq fst
  have high : 2^target p.size 4 < orderOf (current K p z : ZMod p) := by
    rw [current,decode,ZMod.natCast_zmod_val]
    exact strong
  exact many_writes (by omega) hc (ordinary_length hp fst steps high) cost

theorem incompatible (hm : 131072 ≤ M) (cover : J.CoversThree) (w : Writes J)
    (hp : p.Prime) (hb : M ≤ p.size) :
    ∃ z, reached K M p z ∧ J.yes p z = true ∧ 15*p.size^2 < 23*J.steps p z := by
  obtain ⟨z,reach,high⟩ := exists_great K hp (by omega) hb
  have yes := cover p z hp reach high
  exact ⟨z,reach,yes,(wins_slow J (by omega) (Nat.zero_le _) hp w reach high yes).2.2⟩

theorem work_le (hk : 16384 ≤ K) (hm : 8*K ≤ M) (h : reached K M p z) :
    J.steps p z ≤ (J.core hk hm).work p z := by
  obtain ⟨hb,odd,_,ne⟩ := h
  change J.steps p z ≤ J.work p z
  rw [Job.work,ite_eq_right (not_lt.mpr hb),ite_eq_left odd,Job.charged,ne]
  simp
  omega

theorem no_replay_E2 (hk : 16384 ≤ K) (hm : 8*K ≤ M) (cover : J.CoversThree) (w : Writes J)
    {A : Machines} (rep : Handoff.Replays A (J.core hk hm).tree) : ¬ Handoff.E2 A C := by
  rintro ⟨i,deadline⟩
  obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes (2^(i+M+C))
  have hb := Nat.lt_size.mpr large
  obtain ⟨z,reach,high⟩ := exists_great K hp (by omega) (by omega : M ≤ p.size)
  have yes := cover _ _ hp reach high
  have slow := (wins_slow J (C := C) (by omega) (by omega) hp w reach high yes).2.1
  have paid := work_le J hk hm reach
  let B := J.core hk hm
  have len := reach.2.2.1
  obtain ⟨ht,ha⟩ := Tree.extend_leaf ((B.leaf p z).mpr len) [false]
  have late := deadline p hp (by omega) (z++[false]) (by
    rw [List.length_append,len];exact WordScan.width_budget _) ((rep _ _).1.trans (by simp [B,ha]))
  rw [(rep _ _).2,ht,(B.clocks p z len).1] at late
  unfold B at late
  omega

/-- 若所有可达成功叶都这样写回，极少数低阶字的节余付不起共同读入成本。
    本推论不依赖 E2、E3 或 CoversThree。 -/
theorem loses (hk : 16384 ≤ K) (hm : 8*K ≤ M) (w : Writes J)
    (hp : p.Prime) (hb : M ≤ p.size) (hc : C ≤ p.size) :
    ((J.core hk hm).tree p).credit ((CM.U p.size : ℚ)+C) < 0 := by
  by_contra! pos
  obtain ⟨z,len,high,yes,fast⟩ := fast_large (J.core hk hm) K hp (by omega) hc pos
  obtain ⟨reach,win⟩ := (J.core_yes hk hm hb len).mp yes
  have slow := (wins_slow J (by omega) hc hp w reach high win).1
  have paid := work_le J hk hm reach
  omega

theorem no_weakF (hk : 16384 ≤ K) (hm : 8*K ≤ M) (w : Writes J)
    {k : ℕ} (g : Replay.Addr _ ≃ Fin (k+1))
    (ent : g (active (J.core hk hm).plan.start) = 0)
    (valid : Replay.Valid (J.core hk hm).tree) :
    ¬ StackSaving.WeakF ((J.core hk hm).plan.candidate g ent valid).M C := by
  rintro ⟨i,limit⟩
  obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes (2^(i+M+C))
  have hb := Nat.lt_size.mpr large
  let P := (J.core hk hm).plan.candidate g ent valid
  have bound := (div_le_iff₀ (EF.success_pos P hp)).mp (limit p hp (by omega))
  have no := loses J hk hm (C := C) w hp (by omega) (by omega)
  rw [Tree.credit_exact] at no
  exact no.not_ge (sub_nonneg.mpr bound)

end BitRace.ShortOrder.Prefix.Reuse
