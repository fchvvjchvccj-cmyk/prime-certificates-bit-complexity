import BitRace.Replay.EighthPrice
import BitRace.OctantRace

/-! 同一低三位模式。旧门读完标记和三位后才决定，新门可以提前拒绝。
    对固定目标，从最初装帧就选择新编码，两个门可以使用逐位相同的输入。 -/

namespace BitRace.Frame.Eighth.OctantLink

open Replay EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont
open Dispatch Octant

variable {K M n p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
    {hk : 6 ≤ K} {f : Target K} {i : Fin 8}


theorem selection (f : Target K) (n : ℕ) (z : Bits) :
    pick f n z = keep (f (digit K n)) z := by
  have eq : digit 3 (OrderSample.base z) = head (Marked.base z) := by
    apply Fin.ext
    change OrderSample.base z % 8 = (8*OrderSample.base z+3)%64/8
    omega
  rw [pick,keep,eq]

def constant (K : ℕ) (i : Fin 8) : Target K := fun _ => i

theorem chosen (i : Fin 8) (n : ℕ) (z : Bits) :
    pick (constant K i) n z = keep i z := selection _ n z

def three (i j : Fin 8) : Column 3 :=
  ⟨LargeOrder.tape 3 ((Equiv.swap i 0) j),LargeOrder.length _⟩

noncomputable def coding (i : Fin 8) : Fin 8 ≃ Column 3 :=
  Equiv.ofBijective (three i) ((Fintype.bijective_iff_injective_and_card _).mpr (by
    refine ⟨?_,by rw [Fintype.card_fin,Eighth.count];rfl⟩
    intro u v h
    exact (Equiv.swap i 0).injective (LargeOrder.tape_inj 3 (congrArg Subtype.val h))))

theorem tag (e : Lane K ≃ Column (MulDigit.width K)) (hk : 6 ≤ K) (i : Fin 8) :
    Front (codec e hk (constant K i)) (coding i) := by
  intro c x
  have he : Octant.low x = head x.val := by
    apply Fin.ext
    change x.val / 8 % 8 = x.val % 64 / 8
    omega
  refine ⟨LargeOrder.tape (K-3) (Octant.rest hk x) ++ c.val,?_⟩
  change (Octant.code e hk (constant K i) (c,x)).val = (three i _).val ++ _
  simp only [Octant.code,constant,he,three]

def trial (J : Job e (codec e hk f) M S) : Trial e hk f M S where
  L := J.L
  q := J.q
  yes := J.yes
  steps := J.steps
  run n z live _ := J.run n z live

theorem same (J : Job e (codec e hk (constant K i)) M S)
    (large : 16384 ≤ K) (big : 8*K ≤ M) (n : ℕ) (z : Bits) :
    ((trial J).job large big).yes n z = (gate J (tag e hk i) large big i).yes n z ∧
    ((trial J).job large big).steps n z ≤ (gate J (tag e hk i) large big i).steps n z ∧
    (keep i z = true → ((trial J).job large big).steps n z =
      (gate J (tag e hk i) large big i).steps n z) := by
  cases eq : keep i z
  · simp only [Trial.job,trial,chosen,gate,eq,charge,Bool.false_eq_true,↓reduceIte,Bool.false_and]
    exact ⟨trivial,price_le _,by simp⟩
  · simp [Trial.job,trial,chosen,gate,eq,charge,add_comm]

end BitRace.Frame.Eighth.OctantLink
