import BitRace.Replay.EighthGate
import BitRace.Replay.CarryRate
import BitRace.Replay.LateTenth

/-! 在原等长选择空间中使用任意一种低三位模式，不假设它与成功事件独立。
    同一坏字在前筛和后继至多计一次。 -/

namespace BitRace.Frame.Eighth
open Replay EF.Criterion EF.Criterion.Sweep EF.Criterion.MulDigit EF.Criterion.Mont
open Dispatch ShortOrder.Triples Finset

def key (i : Fin 8) (z : Bits) : Bits :=
  decide (i.val%2 = 1) :: decide (i.val/2%2 = 1) :: decide (i.val/4 = 1) :: z

theorem matches_key (i : Fin 8) (z : Bits) : keep i (key i z) = true := by
  rw [keep,decide_eq_true_eq]
  apply Fin.ext
  fin_cases i <;> simp [key,head,Marked.base,OrderSample.base,StackSaving.prepend,Nat.bit] <;> omega

def slice (w : ℕ) (i : Fin 8) := (All (w-3)).image (key i)

theorem keys {w : ℕ} (hw : 3 ≤ w) (i : Fin 8) {z : Bits} (h : z ∈ slice w i) :
    z.length = w ∧ keep i z = true := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  refine ⟨?_,matches_key i y⟩
  simp only [key,List.length_cons,length hy]
  omega

theorem one_eighth {w : ℕ} (hw : 3 ≤ w) (i : Fin 8) :
    (slice w i).sum weight = (1:ℚ)/8 := by
  have inj : Function.Injective (key i) := by
    intro a b h
    simpa [key] using h
  have card : (slice w i).card = 2^(w-3) := by rw [slice,card_image_of_injective _ inj,cardinal]
  calc
    _ = ∑ _z ∈ slice w i, 1/(2:ℚ)^w := by
      apply sum_congr rfl
      intro z hz
      rw [weight,(keys hw i hz).1]
    _ = 1/8 := by
      rw [sum_const,nsmul_eq_mul,card]
      push_cast
      rw [mul_one_div,div_eq_div_iff (by positivity) (by norm_num),
        show (2:ℚ)^w=2^(w-3)*8 by
          rw [show (8:ℚ)=2^3 by norm_num,← pow_add,Nat.sub_add_cancel hw]]
      ring

variable {K M p : ℕ} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)} {d : Mont.Ext K}
  (J : Job e d M S) {D : Finset Bits}

def Hits (p : ℕ) (i : Fin 8) (D : Finset Bits) : Prop :=
  ∀ z, z.length = WordScan.width p.size → keep i z = true → z ∉ D →
    reached K M p z ∧ J.yes p z = true

theorem lower (hk : 16384 ≤ K) (hm : 8*K ≤ M) (big : M ≤ p.size) {i : Fin 8}
    (hit : Hits J p i D) :
    1/8 ≤ ((J.core hk hm).tree p).mass + D.sum weight := by
  let C := J.core hk hm
  let t := C.tree p
  let w := WordScan.width p.size
  have hw : 3 ≤ w := by unfold w WordScan.width; omega
  have sub : slice w i ⊆ t.good ∪ D := by
    intro z hz
    by_cases h : z ∈ D
    · exact mem_union_right _ h
    obtain ⟨len,yes⟩ := keys hw i hz
    have y := (J.core_yes hk hm big len).mpr (hit z len yes h)
    exact mem_union_left _ (mem_filter.mpr ⟨(C.leaf p z).mpr len,((C.spec p z len).2).trans y⟩)
  rw [← one_eighth hw i]
  have le := sum_le_sum_of_subset_of_nonneg (f := weight) sub
    (fun z _ _ => (EF.weight_pos z).le)
  have both : (t.good ∪ D).sum weight + (t.good ∩ D).sum weight =
      t.good.sum weight + D.sum weight := sum_union_inter
  have pos : 0 ≤ (t.good ∩ D).sum weight := sum_nonneg (fun z _ => (EF.weight_pos z).le)
  exact le.trans ((le_add_of_nonneg_right pos).trans both.le)

def Few (p : ℕ) (D : Finset Bits) := 2*(p.size:ℚ)*D.sum weight < 1

theorem small (hb : 131072 ≤ p.size) (few : Few p D) :
    262144 * D.sum weight < 1 := by
  apply lt_of_le_of_lt _ few
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun z _ => (EF.weight_pos z).le))
  exact_mod_cast (by omega : 262144 ≤ 2*p.size)

theorem frequent (hk : 16384 ≤ K) (hm : 8*K ≤ M) (big : M ≤ p.size) {i : Fin 8}
    (hit : Hits J p i D) (few : Few p D) : J.Frequent hk hm 9 p := by
  have a := lower J hk hm big hit
  have b := small (by omega : 131072 ≤ p.size) few
  unfold Job.Frequent
  norm_num
  linarith only [a,b]

variable {c : Fin 8 ≃ Column 3} (tag : Front d c) (hk : 16384 ≤ K) (hm : 8*K ≤ M) (i : Fin 8)

theorem filtered (big : M ≤ p.size) :
    Hits (gate J tag hk hm i) p i ((J.core hk hm).tree p).bad := by
  intro z len hold no
  have mem := ((J.core hk hm).leaf p z).mpr len
  have yes : ((J.core hk hm).tree p).accept z = true :=
    of_not_not (fun h => no (mem_filter.mpr ⟨mem,h⟩))
  obtain ⟨live,win⟩ := (J.core_yes hk hm big len).mp (((J.core hk hm).spec p z len).2.symm.trans yes)
  exact ⟨live,Bool.and_eq_true_iff.mpr ⟨hold,win⟩⟩

theorem served (hp : p.Prime) (big : M ≤ p.size) {w r : ℕ}
    (eq : p-1=w*2^(r+1)) (room : 4 ∣ w) (give : loss p.size ≤ r+1)
    (ok : ShortOrder.Carry.Served J p w r) :
    (gate J tag hk hm i).Frequent hk hm 9 p := by
  apply frequent _ hk hm big (filtered J tag hk hm i big)
  rw [Few,Tree.bad_mass]
  exact ShortOrder.Carry.rare J hk hm hp big eq room give ok

end BitRace.Frame.Eighth
