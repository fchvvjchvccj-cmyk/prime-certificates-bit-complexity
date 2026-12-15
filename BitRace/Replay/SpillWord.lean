import BitRace.Replay.Spill
import BitRace.Replay.RootWord

/-! 用改写后的真实标记集合计数，允许清空低位目标、固定任意类或按低位选择类别。 -/

namespace BitRace.ShortOrder.Triples
open Finset
open scoped Pointwise

variable {p b d H B Q w h r D k j t : ℕ} {A : Finset ℕ} {c : ZMod p}

variable {u f g K n : ℕ} {Z : Finset Bits}

theorem Coupon.tighten (a : Coupon b w r D h k j t u) (g : d ≤ D) (v : f ≤ r) :
    Coupon b w f d h k j t u := by
  have le : tariff b f ≤ tariff b r := by unfold tariff;omega
  refine ⟨a.lo,a.hi,a.cover,by have := a.moment;omega,?_⟩
  exact le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ le)
    (Nat.add_le_add_left (Nat.add_le_add_left g _) _)) a.save

theorem Coupon.either (a : Coupon p.size w r D h k j t u)
    (hp : p.Prime) (hd : 0 < d) (size : d.size+4 ≤ D) (nz : c ≠ 0)
    (len : ∀ z ∈ Z, z.length=w)
    (bad : ∀ z ∈ Z, ((Marked.base z:ZMod p)*c)^12=1 ∨ ((Marked.base z:ZMod p)*c)^d=1) :
    2*p.size*2^r*Z.card < 2^w := by
  have small : (d*12).size ≤ D := by
    apply le_trans _ size
    apply Nat.size_le.mpr
    rw [pow_add]
    have := Nat.lt_size_self d
    omega
  rw [← card_image_of_injective Z Marked.injective]
  apply spill_rate (a.tighten small le_rfl) hp (Nat.mul_pos hd (by decide)) nz
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,hi⟩ := Marked.interval z
    rw [len z hz] at hi
    exact ⟨lt_of_lt_of_le (by positivity) lo,hi⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rcases bad z hz with first|last
    · rw [mul_comm d,pow_mul,first,one_pow]
    · rw [pow_mul,last,one_pow]

theorem Coupon.focus (a : Coupon p.size w (g+f) D h k j t u)
    (hp : p.Prime) (hd : 0 < d) (size : d.size+4 ≤ D) (nz : c ≠ 0)
    (wide : f ≤ w) (P : Focus.Pattern K f) (len : ∀ z ∈ Z, z.length=w)
    (bad : ∀ z ∈ Z, ((Marked.base (Focus.replace P p z):ZMod p)*c)^12=1 ∨
      ((Marked.base (Focus.replace P p z):ZMod p)*c)^d=1) :
    2*p.size*2^g*Z.card < 2^w := by
  apply Focus.pull (f := P) (n := p) wide len
  rw [mul_assoc (2*p.size),← pow_add]
  apply a.either hp hd size nz
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [Focus.replace,List.length_append,(P _).property,List.length_drop,len _ hx]
    omega
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact bad x hx

end BitRace.ShortOrder.Triples
