import LucasLocal

/-! 按实际访问深度逐列记账。平均传递下界始终对同一批输入求和。 -/
namespace BitRace.EF.Criterion.LucasVisits
open LucasLocal Sweep Finset
variable {Q : Type} {w H m L t A T N : ℕ} (p : Policy Q w)

/-- 每趟到达编号 m 的列才记一次，允许到达后不改写。 -/
def count (m : ℕ) : List Q → Rows w → ℕ
  | [], _ => 0
  | q::qs, cs =>
    let y := visit p q cs
    (if m < y.1 then 1 else 0) + count m qs y.2.2

private theorem lengths (q : Q) (cs : Rows w) :
    (visit p q cs).1 ≤ cs.length ∧ (visit p q cs).2.2.length = cs.length := by
  induction cs generalizing q with
  | nil => simp [visit]
  | cons c cs ih =>
    cases h : p.stop q
    · simpa [visit,h] using ih (p.front q c).1
    · simp [visit,h]

private theorem layers (d : ℕ) (h : d ≤ N) :
    (∑ m ∈ Ico H N, if m < d then 1 else 0) = d-H := by
  have eq : (Ico H N).filter (fun i => i < d) = Ico H d := by
    ext i
    simp only [mem_filter,mem_Ico]
    omega
  rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one,Nat.card_Ico]

theorem exactCost (qs : List Q) (cs : Rows w) (hn : cs.length ≤ N) :
    (LucasLocal.run p H qs cs).1 = 4*(w+1)*∑ m ∈ Ico H N, count p m qs cs := by
  induction qs generalizing cs with
  | nil => simp [LucasLocal.run,count]
  | cons q qs ih =>
    obtain ⟨dep,sz⟩ := lengths p q cs
    simp only [LucasLocal.run,count,sum_add_distrib,layers _ (dep.trans hn)]
    rw [ih _ (sz.le.trans hn),mul_add (4*(w+1))]

theorem logAt (qs : List Q) (cs : Rows w) (h : count p m qs cs ≤ t) :
    ∃ f, (LucasLocal.run p H qs cs).2.drop m = play p t f (cs.drop m) := by
  induction qs generalizing t cs with
  | nil =>
    refine ⟨fun _ => none,?_⟩
    simp only [LucasLocal.run]
    clear h
    induction t with
    | zero => rfl
    | succ t ih => exact ih
  | cons q qs ih =>
    simp only [LucasLocal.run] at ⊢
    rw [count] at h
    by_cases he : (visit p q cs).2.2.drop m = cs.drop m
    · obtain ⟨f,hf⟩ := ih (t := t) (visit p q cs).2.2 (by omega)
      exact ⟨f,by rw [hf,he]⟩
    obtain ⟨cross,r,hr⟩ := crosses p q cs m he
    simp only [ite_eq_left (show m < (visit p q cs).1 from cross)] at h
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨f,hf⟩ := ih (t := t) (visit p q cs).2.2 (by omega)
      refine ⟨Fin.cons (α := fun _ => Option Q) (some r) f,?_⟩
      rw [hf,hr]
      simp only [play,Fin.cons_zero,Fin.cons_succ]

variable (src : Fin L → Rows w) (qs : Fin L → List Q)

/-- 同一类的高位输入相同，且高位输出可以区分类内成员。 -/
def Groups (H m A : ℕ) : Prop :=
  ∃ tag : Fin L → Fin A, ∀ i j, tag i = tag j →
    (src i).drop m = (src j).drop m ∧
      ((LucasLocal.run p H (qs i) (src i)).2.drop m =
       (LucasLocal.run p H (qs j) (src j)).2.drop m → i = j)

variable [Fintype Q]

theorem average (g : Groups p src qs H m A) (t : ℕ) :
    (L-A*(Fintype.card Q+1)^t)*(t+1) ≤ ∑ i, count p m (qs i) (src i) := by
  obtain ⟨tag,ok⟩ := g
  let c := fun i => count p m (qs i) (src i)
  let lo := univ.filter (fun i => c i ≤ t)
  let hi := univ.filter (fun i => ¬c i ≤ t)
  choose f hf using fun i : lo =>
    logAt p (H := H) (m := m) (t := t) (qs i) (src i) (mem_filter.mp i.property).2
  have inj : Function.Injective (fun i : lo => (tag i,f i)) := by
    intro i j eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    obtain ⟨same,sep⟩ := ok _ _ a
    exact Subtype.ext (sep (by rw [hf i,hf j,same,b]))
  have small : lo.card ≤ A*(Fintype.card Q+1)^t := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj
  have split : lo.card + hi.card = L := by
    simpa [lo,hi] using card_filter_add_card_filter_not (s := univ) (fun i => c i ≤ t)
  calc
    _ ≤ hi.card*(t+1) := Nat.mul_le_mul_right _ (by omega)
    _ = ∑ _i ∈ hi, (t+1) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ i ∈ hi, c i := sum_le_sum fun i h => by have := (mem_filter.mp h).2;omega
    _ ≤ ∑ i, c i := sum_le_sum_of_subset (subset_univ _)

/-- 可逐分界选择不同的分类与阈值。每项使用同一输入集，允许每个输入有自己的往返表。 -/
theorem joint (A t : ℕ → ℕ) (hn : ∀ i, (src i).length ≤ N)
    (budget : ∀ i, (LucasLocal.run p H (qs i) (src i)).1 ≤ T)
    (groups : ∀ m ∈ Ico H N, Groups p src qs H m (A m)) :
    4*(w+1)*(∑ m ∈ Ico H N, (L-A m*(Fintype.card Q+1)^(t m))*(t m+1)) ≤ L*T := by
  apply le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun m h => average p src qs (groups m h) (t m)))
  rw [sum_comm,mul_sum]
  have h := sum_le_sum (s := univ) fun i _ => (exactCost p (qs i) (src i) (hn i)).symm.le.trans (budget i)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using h

end BitRace.EF.Criterion.LucasVisits
