import tools.e3.StrideNumber

/-! 整数层的精确命中集。覆盖任意块长，无需事先给出候选参数。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

def detects (n : ℕ) := ∃ h r, 2 ≤ h ∧ h < r ∧ n = rep h r

theorem safe (hit : detects n) : ¬ n.Prime := by
  obtain ⟨_,_,lo,hi,rfl⟩ := hit
  exact composite lo hi

theorem low_odd (gs : List ℕ) : Odd (raw gs) := by
  cases gs with
  | nil => exact ⟨0,rfl⟩
  | cons a ys => rw [raw,pow_succ',mul_assoc];exact ⟨_,rfl⟩

theorem exp_le (hn : Odd n) (e : 2^g*n=2^t*m) : t ≤ g := by
  by_contra! lt
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
  rw [pow_add,pow_succ, mul_assoc, mul_assoc] at e
  have a := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^g) e
  obtain ⟨y,hy⟩ := hn
  omega

theorem unique_raw : Function.Injective raw := by
  intro xs ys
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons a l =>
      have := (binary l).1
      have : 0 < 2^(a+1)*raw l := by positivity
      simp only [raw];omega
  | cons a xs ih =>
    cases ys with
    | nil =>
      have := (binary xs).1
      have : 0 < 2^(a+1)*raw xs := by positivity
      simp only [raw];omega
    | cons b ys =>
      simp only [raw,Nat.add_right_cancel_iff,List.cons.injEq]
      intro e
      have same : a=b := by
        have := exp_le (low_odd xs) e
        have := exp_le (low_odd ys) e.symm
        omega
      subst b
      exact ⟨rfl,ih (Nat.eq_of_mul_eq_mul_left (by positivity) e)⟩

theorem exact_test : valid false gs gs.length ↔ detects (raw gs) := by
  refine ⟨hit_of_valid,?_⟩
  rintro ⟨h,r,hh,hr,e⟩
  have same : gs = List.replicate (r-1) (h-1) := by
    apply unique_raw
    rw [rep_eq,Nat.sub_add_cancel (by omega : 1 ≤ h),Nat.sub_add_cancel (by omega : 1 ≤ r),e]
  rw [same]
  refine ⟨h-1,by omega,fun a ha => ?_,?_⟩
  · exact (List.mem_replicate.mp ha).2
  · simp [greater];omega

theorem dominates (hh : 2 ≤ h) (big : h*h < n.size) (hit : shape h n) :
    detects n := by
  obtain ⟨r,rfl⟩ := exponent hit hh
  refine ⟨h,r,hh,?_,rfl⟩
  by_contra! le
  have small := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.mul_le_mul_left h le)
  rw [← one (by omega) r] at small
  have large : 1 < (2:ℕ)^h := one_lt_pow₀ (by decide) (by omega)
  have := Nat.le_mul_of_pos_left (rep h r) (by omega : 0 < 2^h-1)
  have := Nat.lt_size.mp big
  omega

theorem beyond (B M b : ℕ) (f : Octant.Target 16384) (hx : 0 < x) :
    ∃ h n r z, B < h ∧ b < n.size ∧ Liar h r n ∧ x.Coprime n ∧
      Dispatch.reached 16384 M n z ∧ Octant.pick f n z = true ∧ (value n z).Coprime n ∧
      (∀ k, 2 ≤ k → k ≤ B → Early.gate k n = false) ∧ detects n := by
  let h := 2*B+3
  have big : B < h := by unfold h;omega
  have odd : Odd h := ⟨B+1,by unfold h;omega⟩
  have lo : 2 ≤ h := by unfold h;omega
  obtain ⟨n,r,z,sz,a,cp,live,pick,_,unit⟩ :=
    Early.selected lo odd hx M (b+h*h+h) f
  refine ⟨h,n,r,z,big,by omega,a,cp,live,pick,unit,fun k hk le => ?_,
    dominates lo (by omega) a.hit⟩
  exact Bool.eq_false_iff.mpr (fun hit =>
    separate hk (le.trans_lt big) (Nat.lt_size.mp (by omega)) a.hit (gate_iff.mp hit))

end BitRace.Replay.Composite.Stride
