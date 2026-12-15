import tools.e3.FactorLedger

/-! 接入同一验证器并保留原素数后端费用上界。 -/
namespace BitRace.Replay.Composite.FactorGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
open LengthGate (lo digit Sign order higher)
variable {b d r s j k i n h f t z : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Focus EF.Criterion.MulDigit EF.Criterion.Mont
open Ternary
variable {K M p : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Front (Ternary.Coin.Place K M Q S))}

theorem prime_time (ok : Installed (Coin.backend D T hk hm) P)
    (hp : p.Prime) (big : M ≤ p.size) (wide : 16777216 ≤ p.size ∨ p ≠ ones p.size)
    (service : Brief.All T p) (cap : Brief.Cap T p (Coin.cap p.size)) (z : Bits) :
    (P.plan.tree p).time z + 1 < CM.V p.size := by
  have odd := Dispatch.Job.no_even_prime hp (by omega : 2048 ≤ p.size)
  obtain ⟨t,s,empty,clock⟩ := receipt ok odd big (fun hit => safe_length hp.one_lt hit hp)
  have room := rich hk (hm.trans big) s wide
  unfold overhead at room
  cases z with
  | nil => omega
  | cons c tail =>
    rw [clock]
    have work := Coin.cost_prime D T hk hm hp big service cap c
    split at work <;> omega

theorem prime_paid (ok : Installed (Coin.backend D T hk hm) P)
    (hp : p.Prime) (big : M ≤ p.size) (wide : 16777216 ≤ p.size ∨ p ≠ ones p.size)
    (service : Brief.All T p) (cap : Brief.Cap T p (Coin.cap p.size)) :
    (P.plan.tree p).Pays p.size := by
  have odd := Dispatch.Job.no_even_prime hp (by omega : 2048 ≤ p.size)
  obtain ⟨t,s,eq⟩ := charge ok hp odd
  rw [Tree.pays_iff_credit,eq,sub_pos]
  have room := (rich hk (hm.trans big) s wide).trans_le (CM.V_le_U _)
  exact Coin.profit (L:=t) (H:=Coin.base K p.size) room
    (Coin.win D T hk hm hp fun _ => service) (Coin.cost_prime D T hk hm hp big service cap)

theorem close [Fintype S] [Fintype Q] (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (safe : T.Safe) (service : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.All T p)
    (cap : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (Coin.cap p.size))
    (duty : Remaining D T) : D3.Frozen := by
  obtain ⟨P,ok⟩ := insert_guard (Coin.backend D T hk hm)
  have sound : Valid P.plan.tree := by
    apply valid_of_miss ok
    · intro p hp _
      obtain ⟨c,yes⟩ := Coin.win D T hk hm hp (service p hp)
      exact ⟨[c],(Coin.right [c]).mpr ⟨c,rfl,yes⟩⟩
    · intro n _ _ _ z yes
      exact Coin.sound D T safe n z yes
  apply frozen_of_replay (E:=max M 16777216) (F:=max M 16777216) P.plan sound
  · intro b hb n eq z _
    subst b
    rcases Nat.even_or_odd n with even|odd
    · have low := Nat.lt_size.mp (by omega : 2 < n.size)
      have skip := (P.even_limit (Nat.even_iff.mp even) (by omega) z).2
      have gt := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
      have := Nat.le_self_pow (by decide : 2 ≠ 0) n.size
      exact skip.trans_lt (by omega)
    · have big : M ≤ n.size := by omega
      by_cases hp : n.Prime
      · exact prime_time ok hp big (.inl (by omega)) (service n hp big) (cap n hp big) z
      · exact nonprime ok duty hp odd big z
  · intro b hb p hp eq
    subst b
    have big : M ≤ p.size := by omega
    exact prime_paid ok hp big (.inl (by omega)) (service _ hp big) (cap _ hp big)

end BitRace.Replay.Composite.FactorGate
