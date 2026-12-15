import tools.e3.JetInstall

/-! 把双步前端接到原观察器和一位抽样，允许任意证书尾串。 -/
namespace BitRace.Replay.Composite.JetGate

section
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

open LengthGate (packed_bound)

def overhead (K b t : ℕ) := t+9+Coin.base K b

theorem short_room (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (s : schedule n j) :
    overhead K n.size j < CM.V n.size := by
  have := packed_bound hk hb
  have := schedule_limit (by omega) s
  have := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  unfold overhead
  omega

theorem rich (hk : 16384 ≤ K) (hb : 8*K ≤ n.size) (s : schedule n j)
    (big : 16777216 ≤ n.size ∨ n ≠ ones n.size) :
    2*overhead K n.size j + Coin.cap n.size < CM.V n.size := by
  have a := packed_bound hk hb
  have := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  have f : 300*(j+3) ≤ n.size^2 := by
    unfold schedule at s
    split at s
    · obtain ⟨_,ok,rfl⟩ := s
      exact (Nat.mul_le_mul_left 300 (affordable ok)).trans (fine (by tauto))
    · obtain ⟨_,_,le,rfl⟩ := s
      have := Ternary.full_budget (by omega) le
      omega
  unfold overhead Coin.cap
  omega
end

section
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

def residual (D : Scout e ext M Q) (T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S)
    (n t : ℕ) :=
  D.kill n = false → ∀ z, Focus.live (Brief.keep K) M (Sample.width 0) n z →
    overhead K n.size t + T.steps n z < CM.V n.size

theorem receipt (ok : Installed (Coin.backend D T hk hm) P)
    (odd : Odd n) (big : M ≤ n.size) (miss : ¬ rejects n) :
    ∃ t, schedule n t ∧ (P.plan.tree n).time [] + 1 = t+3 ∧
      ∀ c : Bool, ∀ tail : Bits, (P.plan.tree n).time (c::tail) + 1 =
        t+9+D.work T n [c] := by
  have gt := Nat.lt_size.mp (show 1 < n.size by omega)
  obtain ⟨t,s,clock⟩ := fallback ok odd (by omega) miss
  refine ⟨t,s,?_,?_⟩
  · rw [(clock []).2]
    change 1 + t + 1 + 1 = _
    omega
  · intro c tail
    rw [(clock _).2]
    change (Coin.fork (D.work T n) (D.answer T n)).time (c::tail) + t + 1 + 1 = _
    rw [Coin.time]
    omega

theorem live_price (odd : Odd n) (big : M ≤ n.size) (wheel : D.kill n = false)
    (z : Bits) (a : Focus.live (Brief.keep K) M (Sample.width 0) n z) :
    D.work T n z = Coin.base K n.size + T.steps n z := by
  rw [(D.missed T wheel _).2,T.exact_work big odd a.2.2.1,Focus.Engine.used,Coin.base]
  rw [ite_eq_right ((Bool.not_eq_true _).mpr a.2.2.2)]
  rfl

theorem each_word (hk : 16384 ≤ K) (hm : 8*K ≤ M)
    (odd : Odd n) (big : M ≤ n.size) (s : schedule n j) (h : residual D T n j) (c : Bool) :
    j+9+D.work T n [c] < CM.V n.size := by
  have room := short_room hk (hm.trans big) s
  unfold overhead at room
  cases eq : D.kill n with
  | true =>
    have := Coin.stopped D T big odd eq c
    omega
  | false =>
    have len := Coin.length n c
    rw [(D.missed T eq _).2,T.exact_work big odd len,Focus.Engine.used]
    change j+9+(Coin.base K n.size + (if Frame.reject K n (Marked.base [c]) then 0 else T.steps n [c])) < _
    split
    · omega
    next clear =>
      have a := h eq [c] ⟨big,odd,len,Bool.eq_false_iff.mpr clear⟩
      unfold overhead at a
      omega

theorem exact_deadline (ok : Installed (Coin.backend D T hk hm) P)
    (odd : Odd n) (big : M ≤ n.size) (miss : ¬ rejects n) :
    ∃ t, schedule n t ∧ (P.plan.tree n).time [] + 1 = t+3 ∧
      ((∀ z : Bits, z.length ≤ BitRace.budget n.size →
        (P.plan.tree n).time z + 1 < CM.V n.size) ↔ residual D T n t) := by
  obtain ⟨t,s,empty,clock⟩ := receipt ok odd big miss
  refine ⟨t,s,empty,?_⟩
  constructor
  · intro all wheel z live
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (live.2.2.1.trans (Brief.one n.size))
    have a := all [c] (by simp [BitRace.budget];omega)
    rw [clock,live_price odd big wheel _ live] at a
    unfold overhead
    omega
  · intro yes z _
    cases z with
    | nil =>
      have h := short_room hk (hm.trans big) s
      unfold overhead at h
      omega
    | cons c tail => rw [clock];exact each_word hk hm odd big s yes c

def Remaining (D : Scout e ext M Q) (T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S) :=
  ∀ n : ℕ, ¬n.Prime → Odd n → M ≤ n.size → ¬ rejects n →
    ∀ t, schedule n t → residual D T n t

theorem nonprime (ok : Installed (Coin.backend D T hk hm) P) (duty : Remaining D T)
    (bad : ¬n.Prime) (odd : Odd n) (big : M ≤ n.size) (z : Bits) :
    (P.plan.tree n).time z + 1 < CM.V n.size := by
  by_cases hit : rejects n
  · obtain ⟨_,_,a⟩ := early ok odd (by omega) hit
    exact (a z).2.2.2
  obtain ⟨t,s,empty,clock⟩ := receipt ok odd big hit
  cases z with
  | nil =>
    have := short_room hk (hm.trans big) s
    unfold overhead at this
    omega
  | cons c tail => rw [clock];exact each_word hk hm odd big s (duty n bad odd big hit t s) c
end

section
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
  let := Classical.choice (fixed_table (S:=Coin.Place K M Q S))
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
end

end BitRace.Replay.Composite.JetGate
