import tools.e3.PowerRoute

/-! 同一个无界族同时经过三层门禁。对任意安全后端，拒绝时间等价于两个逐字费用不等式。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

open Focus EF.Criterion.MulDigit EF.Criterion.Mont Ternary
variable {K M m : ℕ} {Q : Type}
    {e : Lane K ≃ Column (MulDigit.width K)} {ext : Mont.Ext K}
    {D : Scout e ext M Q} {T : Focus.Engine e ext (Brief.keep K) M (Sample.width 0) S}
    {hk : 16384 ≤ K} {hm : 8*K ≤ M}
    {P : OddPlan (Ternary.Front (Coin.Place K M Q S))}

structure Hard (M m b : ℕ) : Prop where
  large : 131072 ≤ b
  big : M ≤ (ones b).size
  odd : Odd b
  composite : ¬ b.Prime
  fermat : 2^(b-1) ≡ 1 [MOD b]
  strong : ∃ u j : ℕ, Odd u ∧ b-1=u*2^j ∧ 2^u ≡ 1 [MOD b]
  wheel : (ones b).Coprime m
  clear : ∀ x, 0 < x → x ≤ 27 → x.Coprime (ones b)

theorem unbounded (B M m : ℕ) (pos : 0 < m) :
    ∃ b, B < b ∧ Hard M m b ∧ ∀ x, 0 < x → x ≤ B → x.Coprime b ∧ x.Coprime (ones b) := by
  let k := B+M+m+131072
  have high : k < 3^k := Nat.lt_pow_self (by decide : 1 < (3:ℕ))
  have large : k < triple k := by
    have e := (room k).1
    have le : k < (triple k).size := by rw [triple_size];omega
    exact (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).trans_le (Nat.lt_size.mp le)
  have lim : k < 3^(k+3) := high.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have avoid (x : ℕ) (hx : 0 < x) (le : x ≤ k) := avoids k hx (le.trans lim.le)
  have pass := pretends k
  have fermat : 2^(triple k-1) ≡ 1 [MOD triple k] := by
    rw [pass.2.1,pow_mul]
    simpa using pass.2.2.pow (2^gap k)
  have bounds : B < k ∧ M ≤ k ∧ m ≤ k ∧ 131072 ≤ k := by unfold k;omega
  refine ⟨triple k,by omega,⟨by omega,by rw [size_ones];omega,triple_odd k,
    triple_comp k,fermat,⟨_,_,pass⟩,?_,?_⟩,?_⟩
  · exact (Power.transfer (by omega) avoid pos (by omega)).symm
  · exact fun x hx le => Power.transfer (by omega) avoid hx (by omega)
  · exact fun x hx le => ⟨avoid x hx (by omega),Power.transfer (by omega) avoid hx (by omega)⟩

theorem properties (h : Hard M m b) (K : ℕ) :
    let n := ones b
    n.size=b ∧ Odd n ∧ ¬ n.Prime ∧ ¬ Power.rejects n ∧ ¬ Ternary.detects n ∧
    (Odd (2^(b-1)-1) ∧ n-1=(2^(b-1)-1)*2 ∧ 2^(2^(b-1)-1) ≡ 1 [MOD n]) ∧
    ∀ c : Bool, Focus.live (Brief.keep K) M (Sample.width 0) n [c] := by
  have := h.large
  exact ⟨size_ones _,odd_ones (by omega),not_prime (by omega) h.composite,
    escapes (by unfold Stride.Rad;omega) h.odd,mt Ternary.counted (ordinary (by omega)),
    raised (by omega) h.fermat,both_live h.large h.big h.clear K⟩

theorem fixed_sieve [NeZero m] (h : Hard M m b)
    (hk : 16384 ≤ K) (hm : 8*K ≤ M) (safe : Scout.FilterSize M m) :
    (Scout.sieve e ext m hk hm safe).kill (ones b)=false :=
  (Scout.sieve_iff e ext m hk hm safe).mpr h.wheel

theorem requires_both (h : Hard M m b) (wheel : D.kill (ones b)=false)
    (fallback : Coin.Fallback D T) (c : Bool) :
    Coin.allowance K b 0 + T.steps (ones b) [c] < CM.V b := by
  obtain ⟨sz,odd,bad,_,miss,_,live⟩ := properties h K
  have no := ordinary (by have := h.large;omega : 4 ≤ b)
  have r := fallback (ones b) bad odd h.big miss wheel 0
    (iff_of_false (by omega) no) (Nat.zero_le _) [c] (live c)
  rwa [sz] at r

theorem deadline_iff (install : Ternary.Aligned (Coin.backend D T hk hm) P)
    (h : Hard M m b) (wheel : D.kill (ones b)=false) :
    (∀ z : Bits, z.length ≤ BitRace.budget b → (P.plan.tree (ones b)).time z+1 < CM.V b) ↔
      ∀ c : Bool, Coin.allowance K b 0 + T.steps (ones b) [c] < CM.V b := by
  obtain ⟨empty,full⟩ := actual install h.big wheel h.clear
  have lo := h.large
  constructor
  · intro all c
    rw [← full c []]
    exact all [c] (by simp [BitRace.budget];omega)
  · intro cap z _
    cases z with
    | nil =>
      rw [empty]
      have := CM.two_sq_lt_three_V (by omega : 2048 ≤ b)
      nlinarith
    | cons c tail => rw [full];exact cap c

theorem frozen_path (install : Ternary.Aligned (Coin.backend D T hk hm) P)
    (h : Hard M m b) (wheel : D.kill (ones b)=false) (safe : T.Safe)
    (addr : Addr (Ternary.Front (Coin.Place K M Q S) ⊕ OddPlan.Extra) ≃ Fin (k+1))
    (entry : addr (active P.plan.start) = 0) (c : Bool) (tail : Bits) :
    let t := Coin.allowance K b 0 + T.steps (ones b) [c]
    (P.plan.machine addr).v (ones b) (c::tail) = t ∧
    BitRace.run k (compile addr P.plan.K false) false (ones b) (c::tail) t = some (false,[]) ∧
    BitRace.run k (compile addr P.plan.K false) false (ones b) (c::tail) (t-1) = none := by
  obtain ⟨_,odd,bad,_,miss,_,_⟩ := properties h K
  have ans := no_accept install odd h.big miss wheel bad safe (c::tail)
  have fee := (actual install h.big wheel h.clear).2 c tail
  refine ⟨fee,?_⟩
  rw [P.plan.ver_fuel addr entry,P.plan.ver_fuel addr entry,ans,← fee,
    ite_eq_left le_rfl,ite_eq_right (by omega : ¬ (P.plan.tree (ones b)).time (c::tail)+1 ≤
      (P.plan.tree (ones b)).time (c::tail)+1-1)]
  exact ⟨rfl,rfl⟩

end BitRace.Replay.Composite.ShapeTest.Power
