import tools.e3.CoverOrder

/-! 在同一个输入及同一个后端上量化任意尾串。只给实际八列驻留程序计费。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame.Long
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep ShapeTest.Power
open LucasSweep (Codec Full)
open BitRace.Marked.MontGuard
open Focus Ternary

variable {n b : ℕ} (e : Full 16384) (ext : Mont.Ext 16384) (d : Codec 16384)

def scaled (n : ℕ) (c : Bool) :=
  decode n ((2^16384)^(limbs n.size 16384)) (Marked.base [c])

structure Survives (n : ℕ) : Prop where
  big : 1000000000 ≤ n.size
  odd : Odd n
  miss : ¬ rejects n
  cop : n.Coprime 111546435
  auto : Early.auto n = false
  clear : ∀ c : Bool, Frame.reject 16384 n (Marked.base [c]) = false
  loop : ∀ c : Bool, ∀ j : ℕ, LucasWatch.done (LucasWatch.flags n ((scaled n c)^(2^j))) = false

theorem limit (large : 1000000000 ≤ b) :
    CM.V b ≤ LucasCache.total 16384 8 (limbs b 16384) 1821 := by
  let N := limbs b 16384
  have cap : b ≤ 16384*N := by unfold N limbs;omega
  have wide : b+12 ≤ 9*1821*(N-8) := by omega
  have s : 1821*N ≤ 2*((1821*N+1)/2) := by omega
  have t := Nat.mul_le_mul_right (16384*(N-8)) s
  have bound := Nat.mul_le_mul cap wide
  have a := CM.U_upper b
  have v := CM.V_le_U b
  change CM.V b ≤ LucasCache.total 16384 8 N 1821
  rw [LucasCache.total_eq]
  linarith only [a,v,bound,t,Nat.zero_le (N*(N-8)),Nat.zero_le ((1821*N+1)/2*(N-8)),
    Nat.zero_le ((1821*N+1)/2)]

theorem full (h : Survives n) (c : Bool) (t : ℕ) :
    (engine e ext d t).steps n [c] = LucasFocus.outward (limbs n.size 16384) +
      LucasFocus.inward (limbs n.size 16384) +
      (t+1+LucasCache.total 16384 8 (limbs n.size 16384) (t+1)) := by
  have paid (N : ℕ) : LucasHandoff.bill 16384 8 N t (t+1) = LucasCache.total 16384 8 N (t+1) := by
    simp [LucasHandoff.bill,LucasStop.lag,LucasStop.charge,LucasCache.total,add_assoc]
  have start : LucasWatch.done (LucasWatch.flags n (scaled n c)) = false := by
    simpa using h.loop c 0
  have run := full_use n (scaled n c) t (h.loop c)
  unfold scaled at start run
  simp only [engine,LucasFocus.engine,bench,h.auto,Bool.false_eq_true,ite_false,localTime,start,run,paid]

theorem reaches (t : ℕ) : ∃ P, Installed (backend e ext d t) P ∧
    ∀ m, Survives m → ∃ j, schedule m j ∧ (P.plan.tree m).time [] + 1 = j+3 ∧
    ∀ c : Bool, ∀ tail : Bits, (P.plan.tree m).time (c::tail)+1 =
      j+9 + (Coin.base 16384 m.size + (engine e ext d t).steps m [c]) := by
  obtain ⟨P,ok⟩ := insert_guard (backend e ext d t)
  refine ⟨P,ok,fun m h => ?_⟩
  unfold backend at ok
  have big : 131072 ≤ m.size := by have := h.big;omega
  have pass : (wheel e ext).kill m = false :=
    (Scout.sieve_iff e ext _ le_rfl (by decide : 8*16384 ≤ 131072) allowed).mpr h.cop
  obtain ⟨j,s,empty,all⟩ := receipt ok h.odd big h.miss
  refine ⟨j,s,empty,fun c tail => ?_⟩
  have live : Focus.live (Brief.keep 16384) 131072 (Sample.width 0) m [c] :=
    ⟨big,h.odd,Coin.length m c,h.clear c⟩
  rw [all,live_price h.odd big pass _ live]

theorem late : ∃ P, Installed (backend e ext d 1820) P ∧
    ∀ m, Survives m → ∀ c : Bool, ∀ tail : Bits,
      CM.V m.size < (P.plan.tree m).time (c::tail)+1 := by
  obtain ⟨P,ok,r⟩ := reaches e ext d 1820
  refine ⟨P,ok,fun m h c tail => ?_⟩
  obtain ⟨_,_,_,all⟩ := r m h
  rw [all,full e ext d h,show 1820+1=1821 by decide]
  have := limit h.big
  omega

end BitRace.Replay.Composite.JetGate.TenFrame.Long
