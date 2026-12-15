import BitRace.Replay.CoinTail

/-! One marked bit, the original scale and restored frame,
and the partner's same-sweep modulus observer. -/
namespace BitRace.Replay.Composite.Ternary.Coin
open Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M n p j : ℕ} {S Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (D : Scout e d M Q) (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)

abbrev Place (K M : ℕ) (Q S : Type) := Start ⊕ Scout.Addr K M Q S

theorem length (n : ℕ) (b : Bool) : [b].length=Sample.width 0 n.size := by
  rw [Brief.one];rfl

def backend (hk : 16384 ≤ K) (hm : 8*K ≤ M) : Tail (Place K M Q S) :=
  make (L := D.program T) (q := .inl .boot) (work:=D.work T) (answer:=D.answer T)
    fun n b => D.run_core T hk hm (Brief.fits hk hm) n _ (length n b)

theorem sound (safe : T.Safe) (n : ℕ) (z : Bits)
    (yes : (fork (D.work T n) (D.answer T n)).accept z = true) :
    n.Prime ∧ 0 < z.length ∧ z.length ≤ BitRace.budget n.size := by
  obtain ⟨b,rfl,h⟩ := (right z).mp yes
  exact ⟨D.safe T safe n _ (length n b) h,by simp,by simp [BitRace.budget];omega⟩

include hk hm in
theorem win (hp : p.Prime)
    (service : M ≤ p.size → Brief.All T p) :
    ∃ b : Bool, D.answer T p [b]=true := by
  rcases lt_or_ge p.size M with tiny|big
  · exact ⟨false,D.base T p hp tiny _ (length p false)⟩
  obtain ⟨z,hit⟩ := Brief.ready hp (by omega : 2048≤p.size) big (Brief.one p.size) K
  have len : z.length=1 := hit.2.2.1.trans (Brief.one p.size)
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
  exact ⟨b,(D.keeps T hp big [b]).1.trans
    ((T.yes_iff big (length p b)).mpr ⟨hit,service big _ hit⟩)⟩

include hk hm in
theorem cost_prime (hp : p.Prime) (big : M ≤ p.size) (service : Brief.All T p)
    (limit : Brief.Cap T p (cap p.size)) (b : Bool) :
    D.work T p [b] ≤ base K p.size + if D.answer T p [b] then cap p.size else 0 := by
  have odd := Dispatch.Job.no_even_prime hp (by omega : 2048≤p.size)
  have len := length p b
  rw [(D.keeps T hp big _).1,(D.keeps T hp big _).2,T.exact_work big odd len,base,Engine.used]
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  next pass =>
    have hit : Focus.live (Brief.keep K) M (Sample.width 0) p [b] :=
      ⟨big,odd,len,Bool.eq_false_iff.mpr pass⟩
    rw [ite_eq_left ((T.yes_iff big len).mpr ⟨hit,service _ hit⟩)]
    exact limit _ hit

theorem stopped (large : M ≤ n.size) (odd : Odd n) (hit : D.kill n=true) (b : Bool) :
    D.work T n [b] ≤ base K n.size := by
  have h := D.spared T large odd hit [b]
  rw [T.exact_work large odd (length _ _)] at h
  unfold base
  omega

end BitRace.Replay.Composite.Ternary.Coin


/-! Transfer the exact one-coin profit, prime cap and worst
arbitrary-word cost through both early rejection layers. -/
namespace BitRace.Replay.Composite.Ternary.Coin
open Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M n p j : ℕ} {S Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    {D : Scout e d M Q} {T : Engine e d (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Front (Place K M Q S))}

def Fallback (D : Scout e d M Q) (T : Engine e d (Brief.keep K) M (Sample.width 0) S) :=
  ∀ n : ℕ, ¬ n.Prime → Odd n → M ≤ n.size → ¬ detects n → D.kill n=false →
    ∀ j : ℕ, (0 < j ↔ near n) → j ≤ rounds n.size →
      ∀ z, Focus.live (Brief.keep K) M (Sample.width 0) n z →
        allowance K n.size j + T.steps n z < CM.V n.size

theorem paid (install : Aligned (backend D T hk hm) P)
    (hp : p.Prime) (big : M ≤ p.size) (service : Brief.All T p)
    (limit : Brief.Cap T p (cap p.size)) : (P.plan.tree p).Pays p.size := by
  have odd := Dispatch.Job.no_even_prime hp (by omega : 2048≤p.size)
  obtain ⟨i,_,hi,eq⟩ := prime_credit install hp odd
  rw [Tree.pays_iff_credit,eq,sub_pos]
  have room := (budget hk (hm.trans big) hi).trans_le (CM.V_le_U _)
  exact profit (L:=label p.size i) (H:=base K p.size) room
    (win D T hk hm hp fun _ => service) (cost_prime D T hk hm hp big service limit)

theorem handle (install : Aligned (backend D T hk hm) P) (ho : Odd n) (big : M ≤ n.size)
    (service : n.Prime → Brief.All T n) (limit : n.Prime → Brief.Cap T n (cap n.size))
    (fallback : Fallback D T) (z : Bits) : (P.plan.tree n).time z+1 < CM.V n.size := by
  by_cases hit : detects n
  · obtain ⟨_,_,_,all⟩ := rejects install ho (by omega) hit
    exact (all z).2.2.2
  have lo := Nat.lt_size.mp (by omega : 1 < n.size)
  obtain ⟨i,sel,hi,no⟩ := pass install ho (by omega) hit
  have allowed := budget hk (hm.trans big) hi
  let H := base K n.size
  let L := label n.size i
  have room : 2*(L+9+H) + cap n.size < CM.V n.size := allowed
  have each (b : Bool) : D.work T n [b] + L+9 < CM.V n.size := by
    by_cases prime : n.Prime
    · have work : D.work T n [b] ≤ H +
          if D.answer T n [b] then cap n.size else 0 :=
        cost_prime D T hk hm prime big (service prime) (limit prime) b
      split at work <;> omega
    cases eq : D.kill n with
    | true =>
      have work : D.work T n [b] ≤ H := stopped D T big ho eq _
      omega
    | false =>
      have size := length n b
      rw [(D.missed T eq _).2,T.exact_work big ho size,Engine.used]
      change H + (if Frame.reject K n (Marked.base [b]) then 0 else T.steps n [b]) + L+9 < CM.V n.size
      split
      · omega
      next pass' =>
        have act : Focus.live (Brief.keep K) M (Sample.width 0) n [b] :=
          ⟨big,ho,size,Bool.eq_false_iff.mpr pass'⟩
        have cost : L+9+H+T.steps n [b] < CM.V n.size :=
          fallback n prime ho big hit eq i sel hi _ act
        change H + T.steps n [b] + L+9 < _
        omega
  have bound (b : Bool) : D.work T n [b] ≤ CM.V n.size-(L+10) := by
    have := each b
    omega
  have any : ((backend D T hk hm).tree n).time z ≤ CM.V n.size-(L+10)+7 :=
    upper (answer:=D.answer T n) _ bound z
  rw [(no z).2]
  change ((backend D T hk hm).tree n).time z+L+1+1 < CM.V n.size
  omega

end BitRace.Replay.Composite.Ternary.Coin


/-! One common threshold. All odd nonprime paths have to
meet the clock only on a miss of the three successive guards. -/
namespace BitRace.Replay.Composite.Ternary.Coin
open Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
variable {K M n j : ℕ} {S Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
    (D : Scout e d M Q) (T : Engine e d (Brief.keep K) M (Sample.width 0) S)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M)

include hk hm in
theorem close [Fintype S] [Fintype Q]
    (safe : T.Safe) (service : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.All T p)
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (cap p.size))
    (fallback : Fallback D T) : D3.Frozen := by
  obtain ⟨P,ok⟩ := install (backend D T hk hm)
  have valid : Valid P.plan.tree := by
    apply transfer ok
    · intro p hp _
      obtain ⟨b,yes⟩ := win D T hk hm hp (service p hp)
      exact ⟨[b],(right [b]).mpr ⟨b,rfl,yes⟩⟩
    · intro n _ _ _ z yes
      exact sound D T safe n z yes
  apply frozen_of_replay (E:=M) (F:=M) P.plan valid
  · intro b hb n eq z _
    subst b
    rcases Nat.even_or_odd n with even|odd
    · have low := Nat.lt_size.mp (by omega : 2 < n.size)
      have skip := (P.even_limit (Nat.even_iff.mp even) (by omega) z).2
      have gt := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
      have := Nat.le_self_pow (by decide : 2 ≠ 0) n.size
      exact skip.trans_lt (by omega)
    · exact handle ok odd hb (fun h => service n h hb) (fun h => limit n h hb) fallback z
  · intro b hb p hp eq
    subst b
    exact paid ok hp hb (service _ hp hb) (limit _ hp hb)

include hk hm in
theorem solve [Fintype S] [Fintype Q]
    (ans : PowerClass.Shift.Answer T)
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → Brief.Cap T p (cap p.size))
    (fallback : Fallback D T) : D3.Frozen := by
  apply close D T hk hm _ _ limit fallback
  · exact fun n z hit yes => PowerClass.Shift.sound ((ans n z hit).mp yes)
  · exact fun p hp big => PowerClass.Shift.all_prime T ans hp (by omega)

theorem size_pair (g : ℕ) : (raw [g,g]).size=2*g+3 := by
  rw [← Nat.size_eq_bits_len,(binary _).2]
  simp
  omega

theorem odd_hit (hit : detects n) : Odd n.size := by
  obtain ⟨g,rfl,_⟩ := hit
  rw [← Nat.size_eq_bits_len,(binary _).2]
  simp [Nat.odd_iff]
  omega

theorem reachable : detects (raw [65535,65535]) ∧ (raw [65535,65535]).size=131073 ∧
    label 131073 2+3=4456466 := by
  refine ⟨(exact_failed _).mpr ?_,?_,by decide⟩
  · rintro ⟨a,e⟩
    have odd : Odd ((3:ℕ)^a) := (by decide : Odd (3:ℕ)).pow
    rw [← e] at odd
    exact (by decide : ¬ Odd (65535+1:ℕ)) odd
  · rw [size_pair]

end BitRace.Replay.Composite.Ternary.Coin
