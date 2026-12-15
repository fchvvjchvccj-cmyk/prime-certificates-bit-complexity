import RaceFeedCases

/-! 差值可分别带不同的单位缩放，允许冗余代表。未经减二的缩放迹不能直接走此入口。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)
namespace Stream
open LucasSweep (bits Codec ready boot)

variable {n K N x y X Y k : ℕ} {w : Joint.Cert}

/-- 倍率只需在证明中给出，不是送入有限控制机的输入。 -/
def Scaled (n x X : ℕ) := X<2*n ∧ ∃ c : ZMod n, IsUnit c ∧ (X:ZMod n)=c*x

theorem montRep {i : ℕ} (ho : Odd n) (hx : X<2*n)
    (eq : X ≡ (2^K)^i*x [MOD n]) : Scaled n x X := by
  refine ⟨hx,((2^K)^i:ℕ),(ZMod.isUnit_iff_coprime _ _).mpr
    (((Nat.coprime_two_left.mpr ho).pow_left K).pow_left i),?_⟩
  rw [←Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq

theorem scaledEq (a : Scaled n x X) (b : Scaled n y Y) :
    Narrow.hit n X Y=Narrow.hit n x y := by
  obtain ⟨_,r,hr,ex⟩ := a
  obtain ⟨_,s,hs,ey⟩ := b
  apply Bool.eq_iff_iff.mpr
  rw [Narrow.hit,Narrow.hit,decide_eq_true_eq,decide_eq_true_eq,ex,ey,mul_mul_mul_comm]
  exact ⟨fun h e => h (by rw [e,mul_zero]),
    fun h e => h ((hr.mul hs).mul_left_cancel (e.trans (mul_zero _).symm))⟩

theorem scaled (d : Codec K) (u a b : Bits) (hN : 0<N) (hR : 4*n≤(2^K)^N)
    (p : readySix w n=true) (v : rightDigits w n=[x,y])
    (hx : Scaled n x X) (hy : Scaled n y Y) :
    Runs (machine d) (initial K none) u (stack (ready d N X n) a) (stack (ready d N Y n) b)
      (timed (time K N) (.halt (w.run n))) := by
  obtain ⟨ho,_,_,he⟩ := rightPair p v
  rw [←he,←scaledEq hx hy]
  exact halt d u a b (s:=none) ⟨rfl,rfl⟩ hN ho hR hx.1 hy.1

theorem charged (d : Codec K) (j : Replay.Addr (State K) ≃ Fin (k+1)) (u a b c : Bits)
    (hk : 16384≤K) (hb : 8*K≤n.size) (p : readySix w n=true) (v : rightDigits w n=[x,y])
    (hx : Scaled n x X) (hy : Scaled n y Y) :
    let N := LucasWatch.columns K n
    let t := time K N+2
    let eval := fun m => loop (compile j (machine d) false) false m (j (active (initial K none))) u c
      (stack (ready d N X n) a) (stack (ready d N Y n) b) []
    512*t≤n.size^2 ∧ eval t=some (w.run n && c.isEmpty,[]) ∧ eval (t-1)=none ∧
      ((w.run n && c.isEmpty)=true → n.Prime) := by
  obtain ⟨ho,_,_,_⟩ := rightPair p v
  obtain ⟨hN,hR,_⟩ := LucasWatch.fit (by omega : 0<K) (by omega : 0<n)
  have r := scaled d u a b hN hR p v hx hy
  refine ⟨window hk hb,?_,?_,fun yes => Joint.Cert.sound (Bool.and_eq_true _ _ |>.mp yes).1⟩
  · exact (ver j r c _).trans (ite_eq_left le_rfl)
  · exact (ver j r c _).trans (ite_eq_right (by omega))

end Stream
end BitRace.OrbitEnd.Feed
