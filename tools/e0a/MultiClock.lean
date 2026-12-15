import MultiVerify

/-! 精确计入三轨帧和续接位。构造差值代表的算术另计。 -/
namespace BitRace.OrbitEnd.Multi
open EF.Criterion Replay Sweep Feed LucasSweep

def frameBits (K N : ℕ) := (3*K+2)*N+1
def load (K N m : ℕ) := (m+1)*frameBits K N+m
def cost (K N m : ℕ) := load K N m + passes K N m + 2

variable {K N n x y : ℕ} (d : Codec K)

theorem frame (a : Bits) :
    (stack (ready d N x n) a).length = frameBits K N+a.length := by
  rw [stack,List.length_append,List.length_cons,Sweep.layout_length,Zip.len,frameBits,bits]
  ring

theorem sizeTape (xs : List ℕ) (b : Bits) :
    (tape d N n b xs).length = xs.length*frameBits K N+xs.length+1+b.length := by
  induction xs with
  | nil => simp [tape,Nat.add_comm]
  | cons z zs ih =>
    rw [tape,List.length_cons,frame,ih,List.length_cons,Nat.succ_mul]
    omega

theorem loaded (xs : List ℕ) :
    (stack (ready d N x n) []).length +
    (stack (ready d N y n) (tape d N n [] xs)).length = load K N (xs.length+1) := by
  rw [frame,frame,sizeTape,load,Nat.succ_mul,Nat.succ_mul]
  simp only [List.length_nil];omega

theorem budget (hk : 16384≤K) (hb : 8*K≤n.size) {m : ℕ} (hm : 0 < m) :
    let N := LucasWatch.columns K n
    512*(passes K N m+2) ≤ m*n.size^2+512 := by
  have h := Nat.mul_le_mul_left m (Stream.window hk hb)
  dsimp only [LucasWatch.columns] at *
  unfold passes
  nlinarith

theorem examples :
    load 16 3 3=607 ∧ cost 16 3 3=6501 ∧ load 16 1 2=155 ∧ cost 16 1 2=669 ∧
    load 16384 9 3=1769551 ∧ cost 16384 9 3=50874513 ∧
    load 16384 10 3=1966167 ∧ cost 16384 10 3=62425715 := by decide +kernel

end BitRace.OrbitEnd.Multi
