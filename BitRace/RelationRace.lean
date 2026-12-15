import BitRace.Replay.RelationUnits

/-! Transfer to the actual marked word, without assuming that the
controller has a table, external certificate or the order as input. -/
namespace BitRace.Relations
open BitRace.Dispatch BitRace.Octant EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep
open Replay

variable {n p K M : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
  {hk : 6 ≤ K} {f : Octant.Target K} (T : Trial e hk f M S)

def Offered (K n : ℕ) (z : Bits) :=
  ∃ F, ∃ x : Diagram F, batch n F x = true ∧
    Marked.base z ≡ x (key F 1) * AffineBox.radix K n [MOD n]

theorem sound {z : Bits} (ok : Offered K n z) : n.Prime := by
  obtain ⟨_,_,yes,_⟩ := ok
  exact batch_prime yes

theorem complete {z : Bits} (hp : p.Prime) (hb : 131072 ≤ p.size)
    (len : z.length = WordScan.width p.size) (hi : high K p z) : Offered K p z := by
  let : Fact p.Prime := ⟨hp⟩
  let g := (Marked.base z : ZMod p)*Dispatch.scale K p
  let F := orderOf g
  have raw := Frame.raw_base (by omega : 2048 ≤ p.size) len
  have nz : g ≠ 0 := by
    refine mul_ne_zero ?_ (scale_ne hp (by omega) K)
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt raw.1 raw.2
  have big : 2^ShortOrder.height p.size < F := hi
  have sz : p < (F+1)^2 := by
    calc
      _ < 2^p.size := Nat.lt_size_self _
      _ ≤ 2^(ShortOrder.height p.size*2) :=
        Nat.pow_le_pow_right (by decide) (by unfold ShortOrder.height;omega)
      _ ≤ (F+1)^2 := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by omega) 2
  have three : 3 ≤ F := by
    have two : 2 ≤ (2:ℕ)^ShortOrder.height p.size :=
      (show 2 ≤ (2:ℕ)^1 by decide).trans
        (Nat.pow_le_pow_right (by decide) (by unfold ShortOrder.height;omega))
    omega
  refine ⟨F,labels g F,batch_witness hp nz rfl three sz,?_⟩
  rw [key_label g (small_mem _ _ (by decide : 1 ≤ (1:ℕ)) (by decide)),pow_one]
  exact Marked.MontGuard.represented hp.pos (AffineBox.unit_radix hp (by omega) K).symm

def Solves := ∀ n z, reached K M n z → pick f n z = true →
    (T.yes n z = true → Offered K n z) ∧
    (n.Prime → high K n z → Offered K n z → T.yes n z = true)

theorem safe (ok : Solves T) : T.Safe :=
  fun n z hit sel yes => sound ((ok n z hit sel).1 yes)

theorem risk (hp : p.Prime) (hb : 131072 ≤ p.size) (big : M ≤ p.size)
    (ok : Solves T) : T.Risk p (2*p.size) := by
  intro D len picked bad
  apply Marked.scaled_rare hp hb _ (scale_ne hp (by omega) K) len
  intro z hz
  by_contra! h
  have hit := high_reaches hp hb big (K := K) (len z hz) h
  exact bad z hz ⟨hit,(ok p z hit (picked z hz)).2 hp h (complete hp hb (len z hz) h)⟩

theorem frozen [Fintype S] {c : ℕ} (large : 16384 ≤ K) (big : 8*K ≤ M)
    (ok : Solves T)
    (limit : ∀ p : ℕ, p.Prime → M ≤ p.size → T.Limit p (11*p.size^2/20))
    (e3 : ∀ n : ℕ, ¬ n.Prime → M ≤ n.size → T.Due n c) : D3.Frozen := by
  apply T.frozen large big (safe T ok) _ e3
  intro p hp hb
  exact Or.inr ⟨risk T hp (by omega) hb ok,limit p hp hb⟩

end BitRace.Relations
