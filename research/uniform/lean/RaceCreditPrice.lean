import RaceCreditFinish

/-! 按 R0180 中 Parallel.run 的真实时钟逐段计费。
    允许各段独立选择块宽和列数，必须是同一路径上的不重叠调用。 -/
namespace BitRace.OrbitEnd.Credit

theorem squareBound {h : ℕ} (hh : 4≤h) : h^2 ≤ 2^h := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [pow_succ 2 h]
    nlinarith

theorem perSlot (a : Packet) (ha : 1<a.h) : a.points ≤ a.h := by
  have hl := Packet.lower (by omega : 0<a.h)
  by_cases big : 4≤a.h
  · have hu : a.unit≤a.h^2 := by
      unfold Packet.unit
      split
      · exact le_rfl
      · exact Nat.le_self_pow (by decide) _
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hl.trans (hu.trans (squareBound big)))
  obtain ⟨h,t⟩ := a
  change 1<h at ha
  change ¬4≤h at big
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl <;> cases t <;> decide

def price (h K N : ℕ) := (N+2)*(4*(h*(3*K+1)+K+2+1)*N+4)

theorem oneBill {h K N b : ℕ} (wide : b≤K*N) :
    (N+2)*(12*h*b) ≤ price h K N := by
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul_left (12*h) wide).trans
  nlinarith only [Nat.zero_le (h*N),Nat.zero_le (K*N),Nat.zero_le N]

structure Call where
  packet : Packet
  block : ℕ
  cols : ℕ

namespace Call
def bill (c : Call) := price c.packet.h c.block c.cols
def Full (b : ℕ) (c : Call) :=
  1<c.packet.h ∧ 2≤c.cols ∧ b≤c.block*c.cols

theorem fits {n K N R : ℕ} {v : Packet} (hv : 1<v.h) (pos : 0<R) (lt : R<N)
    (ns : n < (2^K)^N) : Full n.size ⟨v,K,N⟩ := by
  rw [←pow_mul] at ns
  exact ⟨hv,by change 2≤N;omega,Nat.size_le.mpr ns⟩

theorem floor {b : ℕ} (c : Call) (full : c.Full b) :
    48*b*c.packet.points ≤ c.bill := by
  obtain ⟨hp,hn,hw⟩ := full
  calc
    _ ≤ 48*b*c.packet.h := Nat.mul_le_mul_left _ (perSlot _ hp)
    _ = 4*(12*c.packet.h*b) := by ring
    _ ≤ (c.cols+2)*(12*c.packet.h*b) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := oneBill hw

theorem blocks {b K : ℕ} (c : Call) (full : c.Full b) (cap : c.block≤K) :
    12*b^2*c.packet.points ≤ K*c.bill := by
  obtain ⟨hp,_,hw⟩ := full
  have he := hw.trans (Nat.mul_le_mul_right c.cols cap)
  calc
    _ ≤ 12*b^2*c.packet.h := Nat.mul_le_mul_left _ (perSlot _ hp)
    _ = b*(12*c.packet.h*b) := by ring
    _ ≤ K*(c.cols+2)*(12*c.packet.h*b) :=
      Nat.mul_le_mul_right _ (he.trans (Nat.mul_le_mul_left _ (by omega)))
    _ = K*((c.cols+2)*(12*c.packet.h*b)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (oneBill hw)

end Call
end BitRace.OrbitEnd.Credit
