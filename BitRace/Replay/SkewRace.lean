import BitRace.Replay.SkewGate
import BitRace.Replay.SkewGrid
import BitRace.Replay.CompactHalf

/-! 从空栈抽样到不等长判据。备用出口只对新比较器仍漏过的输入承担义务。 -/

namespace BitRace.Frame.Factor.Half.Skewed
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Dispatch ShortOrder ShortOrder.Prefix.Reuse Marked.MontGuard
open Focus.Sample

variable {K M n p R T v : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K} {P : Focus.Pattern K 3} {hk : 3+3 ≤ K}

theorem period_bits (eq : n-1=R*T*v) (small : v<R) (high : R ≤ T^2) :
    (v*R).size+4 ≤ Skew.cap n.size := by
  have le : v*R ≤ T^4 := by
    have g := Nat.mul_le_mul (small.le.trans high) high
    rwa [← pow_add] at g
  have val : (v*R)^5 < (2^n.size)^4 := by
    calc
      _ = (v*R)^4*(v*R) := pow_succ _ _
      _ ≤ (v*R)^4*T^4 := Nat.mul_le_mul_left _ le
      _ = (n-1)^4 := by rw [eq,← mul_pow];ring
      _ < _ := Nat.pow_lt_pow_left ((Nat.sub_le n 1).trans_lt (Nat.lt_size_self n)) (by decide)
  rw [← pow_mul] at val
  apply Nat.add_le_add_right _ 4
  apply Nat.size_le.mpr
  by_contra! large
  have ht := Nat.pow_le_pow_left large 5
  rw [← pow_mul] at ht
  exact val.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) (by omega)).trans ht)

def test3 (K n a : ℕ) := Skew.cube n a (lead K n 3) (lastPow K n 3) (rest n 3)

structure Backend (e : Lane K ≃ Column (MulDigit.width K)) (d : Mont.Ext K)
    (F : Focus.Rewrite K) (M : ℕ) (S : Type) where
  L : S → Cmd S
  go : Bool → S
  yes : ℕ → Bits → Bool
  steps : ℕ → Bits → ℕ
  run : ∀ n z, Focus.live F M (Focus.Sample.width 6) n z →
    Runs L (go (decide (rest n 3<lead K n 3))) []
      (stack (output e d (limbs n.size K) n (Marked.base (F.word n z)) 3) []) []
      (TwoTests.ticks (steps n (F.word n z)) (yes n (F.word n z)))
  tests : ∀ n z, Focus.live F M (Focus.Sample.width 6) n z → rest n 3 < lead K n 3 →
    yes n (F.word n z) = test3 K n (current K n (F.word n z))
  other : ∀ n z, Focus.live F M (Focus.Sample.width 6) n z → lead K n 3 ≤ rest n 3 →
    yes n (F.word n z) = true → n.Prime

variable (B : Backend e d (Focus.set hk P) M S) (large : 16384 ≤ K) (big : 8*K ≤ M)

def engine : Focus.Engine e d (Focus.set hk P) M (Focus.Sample.width 6) (Addr K S) where
  L := program e d 3 B.go B.L
  q := entry K 3 S
  yes := B.yes
  steps n z := price K n 3+B.steps n z
  run := by
    intro n z path
    have trace := frame B.go large (big.trans path.1) (by decide : Nat.Prime 3) (by decide)
      path.2.1 (Compact.more large big path) (B.run _ _ path)
    rw [Frame.timed_ticks] at trace
    exact trace

theorem safe : (engine B large big).Safe := by
  intro n z path yes
  rcases lt_or_ge (rest n 3) (lead K n 3) with lt|ge
  · have fit := qualifies large (by decide : Nat.Prime 3) (by decide)
      (Compact.more large big path) lt
    apply Skew.sound fit (a := current K n (Focus.replace P n z))
    rw [← Skew.cube_eq fit path.2.1]
    exact (B.tests n z path lt).symm.trans yes
  · exact B.other n z path ge yes

theorem rate (hp : p.Prime) (hb : M ≤ p.size) (lt : rest p 3<lead K p 3) :
    (engine B large big).Good p (8*p.size) := by
  have hard : 131072 ≤ p.size := by omega
  have fit := qualifies large (by decide : Nat.Prime 3) (by decide) hp.one_lt lt
  obtain ⟨eq,_,hi⟩ := decomposition large (by decide : Nat.Prime 3) (by decide) hp.one_lt
  have bound := period_bits eq lt hi
  have pos := Nat.mul_pos (square (by decide : Nat.Prime 3) hp.one_lt).2.1
    (show 0 < lead K p 3 from pow_pos (by decide) _)
  have wide : 3 ≤ Focus.Sample.width 6 p.size := by
    have := (logarithm hard).1
    unfold Focus.Sample.width amount
    nlinarith
  have short : 2*(Focus.Sample.width 6 p.size+4) ≤ p.size := by
    have := (Focus.Sample.small (by decide : 6≤32) hard).2
    omega
  obtain ⟨_,_,coupon⟩ := Skew.grid6 hard
  intro D len fail
  rw [show 8*p.size=2*p.size*2^2 by ring]
  apply coupon.focus (g:=2) hp pos bound (scale_ne hp (by omega) K) wide P len
  intro z hz
  let y := Focus.replace P p z
  have sy : y.length=Focus.Sample.width 6 p.size := by
    rw [show y=Focus.replace P p z from rfl,Focus.replace,List.length_append,(P _).property,
      List.length_drop,len z hz];omega
  let : Fact p.Prime := ⟨hp⟩
  have cast : (current K p y : ZMod p) = (Marked.base y:ZMod p)*scale K p := by
    rw [current,decode,ZMod.natCast_zmod_val,scale]
  rw [← cast]
  obtain ⟨lo,up⟩ := SquarePart.Tiny.raw short sy
  by_cases early : Frame.reject K p (Marked.base y) = true
  · exact Or.inl (orderOf_dvd_iff_pow_eq_one.mp ((exit_iff hp lo up).mp early))
  right
  by_contra ne
  have live : Focus.live (Focus.set hk P) M (Focus.Sample.width 6) p z :=
    ⟨hb,Job.no_even_prime hp (by omega),len z hz,Bool.eq_false_iff.mpr early⟩
  obtain ⟨a,b⟩ := SquarePart.Tiny.clean hp hard short sy K
  apply fail z hz
  refine ⟨live,(B.tests p z live lt).trans ?_⟩
  unfold test3 lead lastPow
  rw [Skew.cube_eq fit live.2.1]
  exact (Skew.prime_iff fit hp a b).mpr ne

theorem frozen [Fintype S] {a c : ℕ}
    (backup : ∀ p : ℕ, p.Prime → M ≤ p.size → lead K p 3 ≤ rest p 3 →
      (engine B large big).Good p (2*p.size))
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → (engine B large big).Due (fee 6) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → (engine B large big).Due (fee 6) n c) :
    D3.Frozen := by
  apply Focus.Sample.frozen (engine B large big) (by decide) (by decide)
    (by exact show 3≤18 by decide) large big (safe B large big) _ e2 e3
  intro p hp hb
  rcases lt_or_ge (rest p 3) (lead K p 3) with l|g
  · intro D len fail
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2*p.size ≤ 8*p.size))
      (rate B large big hp hb l D len fail)
  · exact backup _ hp hb g

end BitRace.Frame.Factor.Half.Skewed
