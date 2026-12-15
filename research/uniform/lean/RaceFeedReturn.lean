import RaceFeedPass

/-! 从首趟去程之后复用原四轨回扫。允许两个出口接任意合法后继。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)

abbrev Core (K : ℕ) := Mont.State K × Hardware.Flags
def start (K : ℕ) : Core K := (Mont.initial K,Hardware.init)
def rule {K : ℕ} (e : Full K) := attach (Mont.rule e) (Narrow.observe e)

variable {K N n x y : ℕ} {S : Type} {P : S → Cmd S} {e : Full K} {ι : Narrow.Slot K → S}
  {exit : Bool → S} {u a b : Bits} {tree : Replay.Tree}

structure Wired (P : S → Cmd S) (e : Full K) (ι : Narrow.Slot K → S) (exit : Bool → S) : Prop where
  inside : Connected P (rule e) ι
  next : ∀ q s, ι (.done (q,s)) =
    if q.mark then exit (Hardware.accept s) else ι (Narrow.initial K)

def leftCost (K N : ℕ) := 2*(MulDigit.width K+1)*N+2+(N-1)*cost (MulDigit.width K) N

theorem suffix (h : Wired P e ι exit) (ho : Odd n) (hR : 4*n≤(2^K)^N)
    (hx : x<2*n) (hy : y<2*n) (r : ∀ z : ℕ, z<2*n →
      Runs P (exit (Narrow.hit n x y)) u (stack (rows e N 0 y n z 0) a) b tree)
    (i : ℕ) (hi : i<N) :
    let v := both (rule e) (start K) (Mont.frame e N x y n i)
    Runs P (ι (.done v.1)) u (stack v.2 a) b
      (timed ((N-(i+1))*cost (MulDigit.width K) N) tree) := by
  obtain ⟨hz,hc⟩ := Mont.redc ho hR hx hy
  induction hi' : N-i using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    obtain ⟨hw,hm⟩ := Mont.round e (by omega : 0<n) hR hx hy hi
    dsimp only [rule,start]
    rw [attached,h.next,hw]
    by_cases last : i+1=N
    · rw [ite_eq_left (hm.mpr last),last,Nat.sub_self,zero_mul,
        Mont.finish e y n (by omega : x<(2^K)^N),Narrow.verdict e ho hR hz hc]
      exact r _ hz
    · rw [ite_eq_right (mt hm.mp last)]
      have hn : i+1<N := by omega
      have a' := both_runs h.inside _ (ih (N-(i+1)) (by omega) (i:=i+1) hn rfl)
      rw [←timed_add] at a'
      have hl : (Mont.frame e N x y n (i+1)).length=N := by rw [Mont.frame,length_rows]
      rw [hl,show cost (MulDigit.width K) N + (N-(i+1+1))*cost (MulDigit.width K) N = (1+(N-(i+1+1)))*cost (MulDigit.width K) N by ring] at a'
      rw [show 1+(N-(i+1+1))=N-(i+1) by omega] at a'
      exact a'

theorem back (h : Wired P e ι exit) (hN : 0<N) (ho : Odd n) (hR : 4*n≤(2^K)^N)
    (hx : x<2*n) (hy : y<2*n) (r : ∀ z : ℕ, z<2*n →
      Runs P (exit (Narrow.hit n x y)) u (stack (rows e N 0 y n z 0) a) b tree) :
    let v := walk (rule e false) (start K) (rows e N x y n 0 1)
    Runs P (ι (.enter true v.1)) u a (stack (Sweep.flip v.2) b) (timed (leftCost K N) tree) := by
  let l := rows e N x y n 0 1
  let v := walk (rule e false) (start K) l
  have s := suffix h ho hR hx hy r 0 hN
  simp only [Mont.frame,pow_zero,Nat.div_one,Mont.running,Nat.zero_add] at s
  have ht := half_trace (d:=true) (R:=nested h.inside u tree) (q:=v.1) (a:=b) (b:=a)
    (t:=(N-1)*cost (MulDigit.width K) N) (Sweep.flip v.2) s
  have hl : (Sweep.flip v.2).length=N := by rw [flip_length];exact (length_walk _ _ _).trans (length_rows _ _ _ _ _ _ _)
  rw [hl,show (N-1)*cost (MulDigit.width K) N+2*(MulDigit.width K+1)*N+2=leftCost K N by
    unfold leftCost;omega] at ht
  exact ht

end BitRace.OrbitEnd.Feed
