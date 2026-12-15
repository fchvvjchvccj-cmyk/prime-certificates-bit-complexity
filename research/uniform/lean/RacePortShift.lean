import RaceFeedPort
import LucasTrie

/-! 在固定宽度表内做规范化。两侧允许冗余输入，两个缩放因子不必相同。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}

def shift (R n z : ℕ) := (z+n-(2*R)%n)%n

theorem shiftLt (hn : 0<n) (R z : ℕ) : shift R n z<n := Nat.mod_lt _ hn

theorem shifted (hn : 2≤n) (hc : R.Coprime n)
    (hz : X ≡ R*x [MOD n]) : Stream.Scaled n (x+n-2) (shift R n X) := by
  let : NeZero n := ⟨by omega⟩
  have ht := shiftLt (by omega : 0<n) R X
  have hr := Nat.mod_lt (2*R) (by omega : 0<n)
  have eq := (ZMod.natCast_eq_natCast_iff X (R*x) n).mpr hz
  refine ⟨by omega,R,(ZMod.isUnit_iff_coprime _ _).mpr hc,?_⟩
  rw [shift,ZMod.natCast_mod,Nat.cast_sub (by omega : (2*R)%n≤X+n),Nat.cast_add,
    ZMod.natCast_self,add_zero,ZMod.natCast_mod,eq,diff hn,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem corrected (p : readySix w n=true) (v : traces w n=[x,y])
    (hx : X ≡ (2^K)^N*x [MOD n]) (hy : Y ≡ (2^K)^N*y [MOD n]) :
    Narrow.hit n (shift ((2^K)^N) n X) (shift ((2^K)^N) n Y)=w.run n := by
  obtain ⟨hn,ho,_,_,e⟩ := tracePair p v
  have hc := ((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N
  exact (Stream.scaledEq (shifted hn hc hx) (shifted hn hc hy)).trans e

end BitRace.OrbitEnd.Feed.Port
