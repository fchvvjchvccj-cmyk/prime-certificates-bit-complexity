import BitRace.Replay.SoloMarked
import BitRace.Replay.FocusDeadline

/-! 把概率余量 s 与实际改写的 r 位分开，分母为完整原像。
    若后继覆盖所有通过见证的字，额外成功字只会降低失败质量。 -/

namespace BitRace.PlusTrace.Solo.MarkedWord
open ShortOrder.Triples ShortOrder.Prefix.Reuse ShortOrder.SquarePart
open Marked.MontGuard Finset
variable {K n p a q k v w r h i s : ℕ} {z : Bits} {c : Job}

variable {D : Finset Bits} {f : Focus.Pattern K r}

theorem focused (hp : p.Prime) (hb : 131072 ≤ p.size) (h : Valid p c)
    (room : PowerRoom p.size i w (s+r) (c.E.size+4)) (wide : r ≤ w)
    (len : ∀ z ∈ D, z.length=w)
    (miss : ∀ z ∈ D, run K p c (Focus.replace f p z) ≠ true) :
    2*p.size*2^s*D.card < 2^w := by
  apply Focus.pull (f := f) (n := p) wide len
  rw [mul_assoc (2*p.size),← pow_add]
  apply counted (K := K) hp hb h room
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [Focus.replace,List.length_append,(f _).property,List.length_drop,len x hx]
    omega
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact miss x hx

theorem narrow_sample (hp : p.Prime) (hb : 131072 ≤ p.size) (h : Valid p c)
    (gain : p<c.Q^3) (limit : s+r ≤ p.size.size)
    (len : ∀ z ∈ D, z.length=Tiny.width p.size (s+r))
    (miss : ∀ z ∈ D, run K p c (Focus.replace f p z) ≠ true) :
    2*p.size*2^s*D.card < 2^Tiny.width p.size (s+r) :=
  focused hp hb h (narrow hb h gain limit)
    ((Nat.le_add_left _ _).trans (Tiny.parameters hb limit).1) len miss

theorem example_widths :
    Tiny.width 131072 3 = 1014 ∧ Tiny.width 131072 5 = 1667 ∧
    depth 131072 5 (rootLimit 131072) = 6 := by decide +kernel

open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep

variable {S : Type} {M : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
    {d : Mont.Ext K} {hk : r+3 ≤ K} {size : ℕ → ℕ}
    (T : Focus.Engine e d (Focus.set hk f) M size S)

def Served (p : ℕ) (c : Job) := ∀ z, Focus.live (Focus.set hk f) M size p z →
  test p c (current K p (Focus.replace f p z)) = true →
    T.yes p (Focus.replace f p z) = true

theorem good (hp : p.Prime) (hb : 131072 ≤ p.size) (big : M ≤ p.size)
    (h : Valid p c) (serve : Served T p c)
    (room : PowerRoom p.size i (size p.size) (s+r) (c.E.size+4)) (wide : r ≤ size p.size) :
    T.Good p (2*p.size*2^s) := by
  intro D len fail
  apply focused (f := f) hp hb h room wide len
  intro z hz ok
  have front := Bool.and_eq_true _ _ |>.mp ok
  have live : Focus.live (Focus.set hk f) M size p z :=
    ⟨big,Dispatch.Job.no_even_prime hp (by omega),len z hz,Bool.not_eq_true' _ |>.mp front.1⟩
  exact fail z hz ⟨live,serve _ live front.2⟩

end BitRace.PlusTrace.Solo.MarkedWord
