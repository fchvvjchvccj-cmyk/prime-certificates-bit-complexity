import RaceTurnLag

/-! 对每个整除 j 的正块长，向栈顶追加经过的端点。命中后只需回看固定数量的端点。 -/
namespace BitRace.PlusTrace.Turn.History
open Turn.Order
variable {R : Type} [CommRing R] [DecidableEq R]

def seed (q D : ℕ) (v : R) : ℕ → R × List R
  | 0 => (v,[])
  | l+1 =>
    let (x,L) := seed q D v l
    (Strip.binary x (q^D),x::L)

def Ready (q D l : ℕ) (v x : R) (L : List R) : Prop :=
  ∀ i ≤ l, (x::L)[i]?=some (v^(q^((l-i)*D)))

omit [DecidableEq R] in
theorem seeded (q D : ℕ) (v : R) (l : ℕ) :
    let t := seed q D v l
    t.2.length=l ∧ Ready q D l v t.1 t.2 := by
  induction l with
  | zero => simp [Ready,seed]
  | succ l ih =>
    obtain ⟨hl,he⟩ := ih
    simp only [seed,List.length_cons,hl,true_and]
    intro i hi
    cases i with
    | zero =>
      have h := he 0 (Nat.zero_le _)
      simp only [List.getElem?_cons_zero,Option.some.injEq,Nat.sub_zero] at h
      simp only [List.getElem?_cons_zero,Nat.sub_zero,Strip.binary_eq,h,←pow_mul,←pow_add,
        Nat.succ_mul]
    | succ i => simpa using he i (by omega)

omit [DecidableEq R] in
theorem shift {q D l : ℕ} {v x : R} {L : List R} (h : Ready q D l v x L) :
    Ready q D l (v^(q^D)) (Strip.binary x (q^D)) (x::L) := by
  have hx := h 0 (Nat.zero_le _)
  simp only [List.getElem?_cons_zero,Option.some.injEq,Nat.sub_zero] at hx
  intro i hi
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero,Strip.binary_eq,hx,Nat.sub_zero,←pow_mul,←pow_add,
      add_comm D (l*D)]
  | succ i =>
    rw [List.getElem?_cons_succ,h i (by omega),←pow_mul,←pow_add,
      show l-i=(l-(i+1))+1 by omega,Nat.succ_mul,add_comm D]

def chase (q D s : ℕ) (x : R) (L : List R) : Option (List R) :=
  if s≤D ∨ D=0 then
    if Strip.binary x (q^s)=1 then some (x::L) else none
  else
    let w := Strip.binary x (q^D)
    if w=1 then some (x::L) else chase q D (s-D) w (x::L)
termination_by s
decreasing_by omega

theorem extract {q D l : ℕ} {v x : R} {L : List R} (h : Ready q D l v x L) (s : ℕ) :
    (chase q D s x L).bind (fun A => A[l]?) =
      (scan q D s x).map (fun k => v^(q^k)) := by
  induction s using Nat.strong_induction_on generalizing x v L with
  | ind s ih =>
    have hl : (x::L)[l]?=some v := by simpa using h l le_rfl
    rw [chase,scan]
    split
    · split <;> simp [hl]
    next he =>
      dsimp only
      split
      · simp [hl]
      · rw [ih (s-D) (by omega) (shift h),Option.map_map]
        simp only [Function.comp_def,←pow_mul,←pow_add]

theorem depth {q D s : ℕ} {x : R} {L A : List R}
    (h : chase q D s x L=some A) :
    ∃ k, scan q D s x=some k ∧ A.length=L.length+1+k/D := by
  induction s using Nat.strong_induction_on generalizing x L with
  | ind s ih =>
    rw [chase] at h
    rw [scan]
    split at h
    next he =>
      rw [ite_eq_left he]
      split at h
      next hx => cases h;exact ⟨0,by simp [hx]⟩
      · contradiction
    next he =>
      rw [ite_eq_right he]
      dsimp only at h ⊢
      split at h
      next hx => cases h;exact ⟨0,by simp [hx]⟩
      next hx =>
        obtain ⟨k,hk,hl⟩ := ih (s-D) (by omega) h
        refine ⟨D+k,by simp [hx,hk],?_⟩
        rw [add_comm D k,Nat.add_div_right _ (by omega : 0<D)]
        rw [List.length_cons] at hl
        omega

end BitRace.PlusTrace.Turn.History
