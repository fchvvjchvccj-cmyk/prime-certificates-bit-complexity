import tools.e3.ClockBridge
import RaceCoupledScreen

/-! 对 E3 的真实最大观察树，费用条件迫使存在早到的自然成功。
    未结束与自然失败均不计入早到奖励。 -/
namespace BitRace.Coupled
open Replay.Composite Replay.Composite.Clock Replay.Composite.ForceLoop

def fast (B : ℚ) (r : ℕ) : Play → ℕ → ℚ
  | .leaf v,j => if v.getD false ∧ (j:ℚ)*r < B then 1 else 0
  | .ask l h,j => (fast B r l (j+1)+fast B r h (j+1))/2

theorem debt {B : ℚ} {r : ℕ} (p : Play) (j t : ℕ)
    (ok : ready p t) (full : B ≤ ((j+t:ℕ):ℚ)*r) :
    B*(potential p-fast B r p j) ≤ j*(r:ℚ)+expect r p := by
  induction p generalizing j t with
  | leaf v =>
    cases v with
    | none =>
      rw [ready] at ok;subst t
      simpa [potential,fast,expect] using full
    | some z =>
      cases z
      · simp [potential,fast,expect];positivity
      · simp [potential,fast,expect]
        split
        · simp;positivity
        · simp;linarith
  | ask l h il ih =>
    rw [ready] at ok
    have full' : B ≤ ((j+1+(t-1):ℕ):ℚ)*r := by rwa [show j+1+(t-1)=j+t by omega]
    have a := il (j+1) (t-1) ok.2.1 full'
    have b := ih (j+1) (t-1) ok.2.2 full'
    rw [potential,fast,expect]
    push_cast at a b
    linarith

theorem witness {B : ℚ} {r : ℕ} (p : Play) (j : ℕ) (ok : 0<fast B r p j) :
    ∃ z, natural p z=true ∧ ((j+z.length:ℕ):ℚ)*r<B := by
  induction p generalizing j with
  | leaf v =>
    rw [fast] at ok
    split at ok
    · rename_i e;exact ⟨[],by simp [natural,e.1],by simpa using e.2⟩
    · contradiction
  | ask l h il ih =>
    rw [fast] at ok
    by_cases a : 0<fast B r l (j+1)
    · obtain ⟨z,k,m⟩ := il (j+1) a
      exact ⟨false::z,k,by simpa [add_assoc,add_comm,add_left_comm] using m⟩
    · obtain ⟨z,k,m⟩ := ih (j+1) (by linarith)
      exact ⟨true::z,k,by simpa [add_assoc,add_comm,add_left_comm] using m⟩

variable {Q : Type} (P : Core Q wide) (enc : Bits → Columns.Row wide)

theorem necessary {n : ℕ} (low : Cheap P enc n) :
    (extra n.size:ℚ)<2/5*(n.size:ℚ)^2*
      fast (2/5*(n.size:ℚ)^2) (trip n.size) (history P enc n) 0 ∧
    ∃ z, natural (history P enc n) z=true ∧ 90*z.length<n.size := by
  let b := n.size
  let B := 2/5*(b:ℚ)^2
  have width : 9*b ≤ frame b := by unfold frame wide cols;omega
  have h : trip b=4*frame b := by unfold trip frame sweepTime;ring
  have f : B ≤ ((0+288*cols b:ℕ):ℚ)*trip b := by
    rw [h,Nat.zero_add]
    have u : 5*(288*cols b)*(4*frame b) ≥ 2*b^2 := by
      have g : b≤16384*cols b := by unfold cols;omega
      nlinarith [Nat.mul_le_mul g width]
    have v : (5:ℚ)*(288*cols b)*(4*frame b) ≥ 2*(b:ℚ)^2 := by exact_mod_cast u
    unfold B;push_cast;linarith
  have z := debt (history P enc n) 0 (288*cols b) (observed ..) f
  simp only [Nat.cast_zero,zero_mul,zero_add] at z
  have e := early (A:=(extra b:ℚ)) z low
  refine ⟨e,?_⟩
  obtain ⟨w,hw,t⟩ := witness (history P enc n) 0 (pos_of_mul_pos_right
    ((Nat.cast_nonneg _).trans_lt e) (by unfold B;positivity))
  rw [Nat.zero_add,h] at t
  unfold B at t;push_cast at t
  have u : 5*(4*frame b*w.length)<2*b^2 := by
    have : (5:ℚ)*(4*frame b*w.length)<2*(b:ℚ)^2 := by linarith
    exact_mod_cast this
  exact ⟨w,hw,rounds width u⟩
end BitRace.Coupled
