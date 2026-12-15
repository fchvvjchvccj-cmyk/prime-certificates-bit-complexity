import RaceSoloShort

/-! 先试前驱的二幂和三幂，再取第九轮候选表的首项。所有输入都重新核对条件。 -/
namespace BitRace.PlusTrace.Solo

def eligible (n : ℕ) (c : Job) :=
  decide (1<n ∧ 0<c.s ∧ 16*n.size≤c.Q ∧ n-1=c.E*c.Q ∧ n<c.H^3) &&
    EuclidStrip.decideAll c.q

theorem admit_iff {n : ℕ} {c : Job} : eligible n c=true ↔ Valid n c ∧ 16*n.size≤c.Q := by
  rw [eligible,Bool.and_eq_true,decide_eq_true_eq,EuclidStrip.correct]
  constructor
  · rintro ⟨⟨hl,hp,hs,he,hw⟩,hq⟩
    exact ⟨⟨hl,hq,hp,he,hw⟩,hs⟩
  · rintro ⟨h,hs⟩
    exact ⟨⟨h.large,h.pos,hs,h.split,h.room⟩,h.prime⟩

def power (n q j k : ℕ) : Job := ⟨q,j,k-j,(n-1)/q^k⟩

def dyadic (n : ℕ) :=
  power n 2 ((n.size+2)/3-1) (Route.ones (n-2).bits)

def triadic (n : ℕ) :=
  power n 3 ((2*n.size+8)/9-1) (Lift.depth n.size (n-1))

def head (n : ℕ) : Job :=
  let q := ((Cover.suggest n).2.head?).getD 1
  ⟨q,0,1,(n-1)/q⟩

def select (n : ℕ) : Option Job :=
  if n.size<36 then none
  else if eligible n (dyadic n) then some (dyadic n)
  else if eligible n (triadic n) then some (triadic n)
  else if eligible n (head n) then some (head n)
  else none

theorem selected {n : ℕ} {c : Job} (h : select n=some c) :
    36≤n.size ∧ Valid n c ∧ 16*n.size≤c.Q := by
  unfold select at h
  split at h
  · contradiction
  next hb =>
    refine ⟨by omega,admit_iff.mp ?_⟩
    split at h
    next ht => cases h;exact ht
    split at h
    next ht => cases h;exact ht
    split at h
    next ht => cases h;exact ht
    contradiction

def span (n : ℕ) :=
  match select n with
  | some c => width n c
  | none => max 1 (n.size-1)

def accept (n a : ℕ) :=
  match select n with
  | some c => test n c a
  | none => Cover.auto n a

theorem span_bound (n : ℕ) : 0<span n ∧ span n≤ max 1 (n.size-1) := by
  unfold span
  split
  next c he =>
    obtain ⟨hb,h,hs⟩ := selected he
    exact ⟨width_pos h hb,(width_le h hs).trans (le_max_right _ _)⟩
  · exact ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),le_rfl⟩

theorem safe {n a : ℕ} (h : accept n a=true) : n.Prime := by
  unfold accept at h
  split at h
  next c he => exact sound (selected he).2.1 h
  · exact Cover.auto_safe h

end BitRace.PlusTrace.Solo
