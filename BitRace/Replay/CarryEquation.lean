import BitRace.Replay.Composite.Structure

/-! 当 n 的 F 进制低部等于 F+1 时，越过立方门槛后也能消去所有进位。
    商形为 1 + F² L，F 为偶数，L² ≤ F。此处完全不需要因子列表。 -/

namespace BitRace.ShortOrder.Carry

open Replay.Composite

variable {n F x y j L d : ℕ}

theorem from_visible (hf : 0 < F) (hu : n = F*(F*d+1)+1) (v : Visible n F) :
    ∃ x y j : ℕ, 0 < x ∧ x ≤ y ∧ 0 < j ∧ x+y = 1+F*j ∧ x*y+j = d := by
  obtain ⟨x,y,hx,hxy,h⟩ := split_visible hu v
  have eq : F*d+1 = F*(x*y)+(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left hf
    nlinarith only [hu,h]
  have lt : x*y < d := by
    by_contra! hd
    have := Nat.mul_le_mul_left F hd
    omega
  exact ⟨x,y,d-x*y,hx,hxy,by omega,by rw [Nat.mul_sub];omega,by omega⟩

theorem low (hf : 0 < F) (hu : n = F*(F*d+1)+1) (small : d ≤ F) :
    ¬ Visible n F := by
  intro v
  obtain ⟨x,y,j,hx,hy,hj,hs,hp⟩ := from_visible hf hu v
  have prod : x+y ≤ x*y+1 := by nlinarith
  have := Nat.le_mul_of_pos_right F hj
  omega

theorem parity (ev : Even F) (hs : x+y = 1+F*j) (hp : x*y+j = F*L) : Even j := by
  have hs' : x%2+y%2 ≡ 1 [MOD 2] := by
    rw [Nat.ModEq,← Nat.add_mod,hs]
    have := Nat.even_iff.mp (ev.mul_right j)
    omega
  change (x%2+y%2)%2=1%2 at hs'
  have hp' := Nat.even_iff.mp (ev.mul_right L)
  rw [← hp,Nat.add_mod,Nat.mul_mod] at hp'
  rw [Nat.even_iff]
  rcases (show x%2=0 ∨ y%2=0 by omega) with a|a <;> rw [a] at hp' <;> simp at hp' <;> omega

theorem short (ev : Even F) (hx : 0 < x) (hy : x ≤ y) (hj : 0 < j)
    (hs : x+y = 1+F*j) (hp : x*y+j = F*L) : x < L ∧ j < L := by
  have he := Nat.even_iff.mp (parity ev hs hp)
  have h₂ : F*2 ≤ F*j := Nat.mul_le_mul_left _ (by omega)
  have ly : F < y := by omega
  have p : x+y ≤ x*y+1 := by nlinarith
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := F)
    nlinarith
  · exact Nat.lt_of_mul_lt_mul_left (a := F) (by omega)

theorem exact_carry (hf : 0 < F) (ev : Even F) (hx : 0 < x) (hy : x ≤ y) (hj : 0 < j)
    (hs : x+y = 1+F*j) (hp : x*y+j = F*L) (small : L^2 ≤ F) :
    x+j = x^2 ∧ x*j = L := by
  obtain ⟨a,b⟩ := short ev hx hy hj hs hp
  have lo : x+j < F := by nlinarith
  have hi : x^2 < F := lt_of_lt_of_le (Nat.pow_lt_pow_left a (by decide)) small
  have eq : x+j+F*(x*j) = x^2+F*L := by nlinarith only [congrArg (fun w => x*w) hs,hp]
  have md := congrArg (fun w => w%F) eq
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi] at md
  exact ⟨md,Nat.eq_of_mul_eq_mul_left hf (by omega)⟩

def Probe (L : ℕ) := ∃ x : ℕ, 2 ≤ x ∧ L = x^2*(x-1)

theorem visible_iff (hf : 0 < F) (ev : Even F) (hu : n = F*(F*(F*L)+1)+1)
    (small : L^2 ≤ F) : Visible n F ↔ Probe L := by
  constructor
  · intro v
    obtain ⟨x,y,j,hx,hy,hj,hs,hp⟩ := from_visible hf hu v
    obtain ⟨a,b⟩ := exact_carry hf ev hx hy hj hs hp small
    have lb : 2 ≤ x := by nlinarith
    refine ⟨x,lb,?_⟩
    have he : j = x*(x-1) := by rw [Nat.mul_sub,mul_one,← sq];omega
    rw [← b,he];ring
  · rintro ⟨x,hx,rfl⟩
    let j := x*(x-1)
    let y := 1+F*j-x
    have hi : x ≤ F*j := (Nat.le_mul_of_pos_right x (by omega : 0 < x-1)).trans
      (Nat.le_mul_of_pos_left j hf)
    have pos : 0 < y := by unfold y;omega
    have hs : x+y = 1+F*j := by unfold y;omega
    have cj : x+j=x^2 := by unfold j;rw [Nat.mul_sub,mul_one,← sq];exact Nat.add_sub_of_le (by nlinarith)
    have hp : x*y+j = F*(x^2*(x-1)) := by
      rw [show x^2*(x-1) = x*j by unfold j;ring]
      nlinarith only [congrArg (fun w => x*w) hs,cj]
    have split : n = (F*x+1)*(F*y+1) := by
      rw [hu,← hp]
      nlinarith only [congrArg (fun w => F*w) hs]
    have big : 1 < F*x+1 := by have : 0 < F*x := by positivity
                               omega
    have top : F*x+1 < n := by
      rw [split]
      exact lt_mul_of_one_lt_right (by omega) (by simpa using Nat.mul_pos hf pos)
    exact ⟨_,big,top,⟨_,split⟩,by simp⟩

end BitRace.ShortOrder.Carry
