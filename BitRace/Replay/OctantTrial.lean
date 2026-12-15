import BitRace.Replay.OctantMass
import BitRace.Replay.OctantGate
import BitRace.Replay.OctantPay

/-! 剩余时间和成功率只约束选中字，损失仍须包括前筛拒绝。 -/
namespace BitRace.Octant.Trial
open Replay BitRace.Dispatch EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Finset

variable {S : Type} {K M n p : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
    {hk : 6 ≤ K} {f : Target K} (T : Trial e hk f M S)

def Safe := ∀ n z, reached K M n z → pick f n z = true → T.yes n z = true → n.Prime

def Limit (n s : ℕ) :=
  ∀ z, reached K M n z → pick f n z = true → T.steps n z ≤ s

def Due (n c : ℕ) := ∀ z, reached K M n z → pick f n z = true →
  fixed K n.size + T.steps n z + 9 ≤ CM.V n.size + c + WordScan.width n.size

def Risk (p k : ℕ) := ∀ D : Finset Bits,
  (∀ z ∈ D, z.length = WordScan.width p.size) → (∀ z ∈ D, pick f p z = true) →
  (∀ z ∈ D, ¬ (reached K M p z ∧ T.yes p z = true)) →
  k*D.card < 2^WordScan.width p.size

theorem safe (large : 16384 ≤ K) (big : 8*K ≤ M) (ok : T.Safe) :
    (T.job large big).Safe := by
  intro n z hit yes
  by_cases chosen : pick f n z = true
  · exact ok n z hit chosen (by simpa [job,chosen] using yes)
  · simp [job,chosen] at yes

theorem deadline (large : 16384 ≤ K) (big : 8*K ≤ M) (hn : M ≤ n.size) (c : ℕ) :
    (T.job large big).Remaining n c ↔ T.Due n c := by
  constructor
  · intro h z hit chosen
    have le := h z hit
    simp only [job,chosen,↓reduceIte] at le
    omega
  · intro h z hit
    have paid := room_e2 (b := n.size) (by omega) (forward large (big.trans hn))
    by_cases chosen : pick f n z = true
    · have := h z hit chosen
      simp only [job,chosen,↓reduceIte]
      omega
    · have le := price_le (view f n z)
      simp only [job,ite_eq_right chosen]
      omega

theorem time_prime (large : 16384 ≤ K) (big : 8*K ≤ M) (hn : M ≤ n.size)
    (limit : T.Limit n (11*n.size^2/20)) : (T.job large big).Remaining n 0 := by
  rw [deadline T large big hn]
  intro z hit chosen
  have := limit z hit chosen
  have paid := room_e2 (b := n.size) (by omega) (forward large (big.trans hn))
  omega

theorem price_bound (large : 16384 ≤ K) (big : 8*K ≤ M) (hp : p.Prime) (hb : M ≤ p.size)
    {s : ℕ} (lim : T.Limit p s) :
    let t := ((T.job large big).core large big).tree p
    (∀ z ∈ chosen f p t, t.cost z ≤ fixed K p.size+8+s) ∧
    (∀ z ∈ t.leaves, z ∉ chosen f p t → t.cost z ≤ fixed K p.size+4) := by
  let J := T.job large big
  let C := J.core large big
  have odd := Job.no_even_prime hp (by omega)
  constructor
  · intro z hz
    obtain ⟨mem,picked⟩ := mem_filter.mp hz
    have len := (C.leaf p z).mp mem
    rw [J.exact_cost large big hb odd len,Job.charged]
    split
    · omega
    next clear =>
      have le := lim z ⟨hb,odd,len,Bool.eq_false_iff.mpr clear⟩ picked
      simp only [J,job,picked,↓reduceIte]
      omega
  · intro z mem out
    have skip : ¬ pick f p z = true := fun h => out (mem_filter.mpr ⟨mem,h⟩)
    have len := (C.leaf p z).mp mem
    rw [J.exact_cost large big hb odd len,Job.charged]
    split
    · omega
    · simp only [J,job,ite_eq_right skip]
      exact Nat.add_le_add_left (price_le _) _

theorem loss (large : 16384 ≤ K) (big : 8*K ≤ M) (hb : M ≤ p.size)
    {k : ℕ} (ratio : T.Risk p k) :
    let t := ((T.job large big).core large big).tree p
    (k:ℚ)*(lost t (chosen f p t)).sum weight < 1 := by
  let J := T.job large big
  let C := J.core large big
  let t := C.tree p
  let D := lost t (chosen f p t)
  have len (z) (hz : z ∈ D) := (C.leaf p z).mp (mem_filter.mp (mem_filter.mp hz).1).1
  have hit (z) (hz : z ∈ D) : pick f p z = true := (mem_filter.mp (mem_filter.mp hz).1).2
  have fail (z) (hz : z ∈ D) : ¬ (reached K M p z ∧ T.yes p z = true) := by
    rintro ⟨h,y⟩
    have ok : J.yes p z = true := by simp [J,job,hit z hz,y]
    have core := (J.core_yes large big hb (len z hz)).mpr ⟨h,ok⟩
    exact (mem_filter.mp hz).2 (((C.spec p z (len z hz)).2).trans core)
  change (k:ℚ)*D.sum weight < 1
  rw [equal_weight len,← mul_div_assoc,div_lt_one (by positivity)]
  exact_mod_cast ratio D len hit fail

end BitRace.Octant.Trial
