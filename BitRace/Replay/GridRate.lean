import BitRace.Replay.GridRoom
import BitRace.Replay.SoloSamples

/-! 将高次约数矩与单因子窗口直接接到后继。字的长度、实际改写位数和质量余量三者独立。 -/

namespace BitRace.PlusTrace.Solo.MarkedWord
open ShortOrder.Triples ShortOrder.Prefix.Reuse ShortOrder.SquarePart
open Marked.MontGuard Finset EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep
variable {K n p a q k v w r h i s f : ℕ} {z : Bits} {c : Job}

def Enough (b w r : ℕ) : Prop :=
  2*(w+4) ≤ b ∧ ∃ h k j t u, Coupon b w r (rootLimit b) h k j t u

theorem grid (hb : 131072 ≤ n) : Enough n (Focus.Sample.width 3 n) 5 := by
  have h := (Focus.Sample.small (by decide : 3≤32) hb).2
  exact ⟨by omega,_,_,_,_,_,grid_coupon hb⟩

theorem first : Enough 131072 776 5 ∧ Enough 131072 753 3 :=
  ⟨⟨by decide,_,_,_,_,_,grid_131072.1⟩,⟨by decide,_,_,_,_,_,grid_131072.2⟩⟩

variable {P : Focus.Pattern K f} {S : Type} {M : ℕ}
  {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K} {hk : f+3 ≤ K}
  {size : ℕ → ℕ} (T : Focus.Engine e d (Focus.set hk P) M size S)

theorem compact (hp : p.Prime) (hb : 131072 ≤ p.size) (big : M ≤ p.size)
    (valid : Valid p c) (gain : p<c.Q^3) (serve : Served T p c)
    (a : Enough p.size (size p.size) r) (wide : f ≤ size p.size) (free : s+f ≤ r) :
    T.Good p (2*p.size*2^s) := by
  obtain ⟨short,_,_,_,_,_,coupon⟩ := a
  have sz : c.E.size+4 ≤ rootLimit p.size := Nat.add_le_add_right (period_bits valid gain) _
  intro D len fail
  apply (coupon.tighten le_rfl free).focus hp valid.period sz
    (Dispatch.scale_ne hp (by omega) K) wide P len
  intro z hz
  have eq : (Focus.replace P p z).length=size p.size := by
    rw [Focus.replace,List.length_append,(P _).property,List.length_drop,len _ hz];omega
  apply lost hp hb valid short eq
  intro ok
  have front := Bool.and_eq_true _ _ |>.mp ok
  have live : Focus.live (Focus.set hk P) M size p z :=
    ⟨big,Dispatch.Job.no_even_prime hp (by omega),len z hz,Bool.not_eq_true' _ |>.mp front.1⟩
  exact fail z hz ⟨live,serve _ live front.2⟩

end BitRace.PlusTrace.Solo.MarkedWord
