import BitRace.Replay.BriefGuard
import BitRace.Replay.LogBalance

/-! With a short word of positive grid size, the guard can lose
at most the multiplicity of one rewritten word. -/
namespace BitRace.Brief
open Replay Focus EF.Criterion EF.Criterion.MulDigit EF.Criterion.Mont EF.Criterion.Sweep
open Finset

variable {C b r K M p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}

theorem short_length (hb : 131072 ≤ b) (hc : C ≤ 3) :
    12*(Sample.width C b+4) < b := by
  obtain ⟨a,h⟩ := Sample.logarithm hb
  have up := Nat.mul_le_mul_right (b.size*(b.size+1)) hc
  unfold Sample.width Sample.amount
  nlinarith [Nat.mul_le_mul_left (b.size^2) a]

theorem multiplicity (f : Focus.Pattern K r) {D : Finset Bits} (wide : r ≤ Sample.width C p.size)
    (len : ∀ z ∈ D, z.length = Sample.width C p.size)
    (single : ∀ z ∈ D, ∀ w ∈ D, Focus.replace f p z = Focus.replace f p w) :
    D.card ≤ 2^r := by
  classical
  let tag (z : ↥D) : List.Vector Bool r :=
    ⟨z.val.take r,by rw [List.length_take,len z.val z.property,min_eq_left wide]⟩
  have inj : Function.Injective tag := by
    intro i j eq
    have head : i.val.take r = j.val.take r := congrArg Subtype.val eq
    have tail : i.val.drop r = j.val.drop r :=
      List.append_cancel_left (single i.val i.property j.val j.property)
    exact Subtype.ext (by
      simpa only [List.take_append_drop] using
        congrArg₂ (fun a b : Bits => a ++ b) head tail)
  have cards := Fintype.card_le_of_injective tag inj
  rw [Fintype.card_coe,Fintype.card_congr (Equiv.vectorEquivFin Bool r),Fintype.card_fun] at cards
  simpa using cards

variable {hk : r+3 ≤ K} {f : Focus.Pattern K r}
  (T : Engine e d (Focus.set hk f) M (Sample.width C) S)

def Complete (p : ℕ) := ∀ z, live (Focus.set hk f) M (Sample.width C) p z →
    T.yes p ((Focus.set hk f).word p z) = true

theorem risk (hp : p.Prime) (hs : 131072 ≤ p.size) (big : M ≤ p.size)
    (hc : C ≤ 3) (pos : 0 < C) (hr : r ≤ 18) (ok : Complete T p) :
    T.Good p (2*p.size) := by
  intro D len no
  obtain ⟨lg,_⟩ := Sample.logarithm hs
  have base : 1+p.size.size+r ≤ Sample.width C p.size := by
    have boost := Nat.mul_le_mul_right (p.size.size*(p.size.size+1)) pos
    unfold Sample.width Sample.amount
    nlinarith
  have wide : r ≤ Sample.width C p.size := by omega
  have blocked (z) (h : z ∈ D) :
      Frame.reject K p (Marked.base (Focus.replace f p z)) = true := by
    by_contra! clear
    have hit : live (Focus.set hk f) M (Sample.width C) p z :=
      ⟨big,Dispatch.Job.no_even_prime hp (by omega),len z h,Bool.eq_false_iff.mpr clear⟩
    exact no z h ⟨hit,ok z hit⟩
  have small (z) (h : z ∈ D) : 12*((Focus.replace f p z).length+4) < p.size := by
    have eq : (Focus.replace f p z).length = z.length := (Focus.set hk f).len p z
      (show r ≤ z.length by rw [len z h];exact wide)
    rw [eq,len z h]
    exact short_length hs hc
  have count := multiplicity f wide len fun z hz w hw =>
    only_one hp (by omega) (small z hz) (small w hw) (blocked z hz) (blocked w hw)
  calc
    _ ≤ 2*p.size*2^r := Nat.mul_le_mul_left _ count
    _ < 2*2^p.size.size*2^r := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by decide)) (by positivity)
    _ ≤ _ := by
      rw [← pow_succ',← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem grid_frozen [Fintype S] {a c : ℕ} (hc : C ≤ 3) (pos : 0 < C) (hr : r ≤ 18)
    (large : 16384 ≤ K) (big : 8*K ≤ M) (safe : T.Safe)
    (ok : ∀ p : ℕ, p.Prime → M ≤ p.size → Complete T p)
    (e2 : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Due (Sample.fee C) p a)
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due (Sample.fee C) n c) : D3.Frozen := by
  apply Sample.frozen T (by omega) pos hr large big safe _ e2 e3
  exact fun p hp h => risk T hp (by omega) h hc pos hr (ok p hp h)

end BitRace.Brief
