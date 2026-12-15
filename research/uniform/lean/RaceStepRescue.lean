import RaceStepPeel

/-! 在调用大候选的确定性素性算法之前，用一个固定阶乘分离真因子。 -/
namespace BitRace.PlusTrace.Step
open Solo Finset

def factor (n : ℕ) := Nat.gcd (Solo.head n).q (Nat.factorial 2048)

def job (n q : ℕ) : Job :=
  let h := (n.size-1)/(3*(q.size-1))
  let v := peel q (n-1).size.size (n-1)
  ⟨q,h,v.2-h,v.1⟩

def rescue (n : ℕ) : Option Job :=
  if 36≤n.size ∧ n%4=3 ∧ n%3=2 then
    let q := factor n
    if 1<q ∧ q<(Solo.head n).q ∧ q≤2048 then
      let c := job n q
      if admit n c then some c else none
    else none
  else none

variable {n p : ℕ} {c : Job}

theorem rescued (he : rescue n=some c) :
    36≤n.size ∧ Solo.select n=none ∧ Valid n c ∧ 16*n.size≤c.Q := by
  simp only [rescue] at he
  split at he
  next hb =>
    split at he
    next hq =>
      have hn : ¬(Solo.head n).q.Prime := by
        intro h
        have hd : factor n ∣ (Solo.head n).q := Nat.gcd_dvd_left _ _
        rcases h.eq_one_or_self_of_dvd _ hd with h|h <;> omega
      split at he
      next ht =>
        cases he
        exact ⟨hb.1,absent hb.2.1 hb.2.2 hn hb.1,admit_iff.mp ht⟩
      · contradiction
    · contradiction
  · contradiction

def sizeFor (n : ℕ) (c : Job) :=
  if Fold.room n.size c.E.size 0 (Fold.depth n.size c.E.size 0) then
    min (best n c) (Fold.useWidth n.size c.E.size)
  else best n c

def width (n : ℕ) := match rescue n with
  | some c => sizeFor n c
  | none => Fold.pick n

def judge (n a : ℕ) := match rescue n with
  | some c => Solo.test n c a
  | none => Solo.accept n a

theorem safe {a : ℕ} (ha : judge n a=true) : n.Prime := by
  unfold judge at ha
  split at ha
  next c he => exact Solo.sound (rescued he).2.2.1 ha
  · exact Solo.safe ha

theorem bounds (n : ℕ) : 0<width n ∧ width n ≤ Fold.pick n := by
  unfold width
  split
  next c he =>
    obtain ⟨hb,hh,h,hs⟩ := rescued he
    rw [full hb hh]
    have hp := best_pos h hb
    have hl := (best_le n c).trans (width_le h hs)
    unfold sizeFor
    split
    next hr => exact ⟨lt_min hp (Fold.fit hr).pos,(min_le_left _ _).trans hl⟩
    · exact ⟨hp,hl⟩
  · exact ⟨(Fold.bounds n).1,le_rfl⟩

theorem rate [Fact p.Prime] (hb : 36≤p.size) :
    scale p*((Icc 1 (2^width p)).filter fun a => judge p a=false).card ≤ 2^width p := by
  unfold width judge
  cases he : rescue p with
  | none => exact Fold.misses hb
  | some c =>
    obtain ⟨_,_,h,hs⟩ := rescued he
    change scale p*(bad p c (2^sizeFor p c)).card ≤ 2^sizeFor p c
    have old := best_rate h hb hs
    unfold sizeFor
    split
    next hr =>
      rcases le_total (best p c) (Fold.useWidth p.size c.E.size) with hl|hl
      · rw [min_eq_left hl];exact old
      rw [min_eq_right hl]
      have hf := Fold.fit hr
      apply Fold.rate hb h.period le_rfl hf 1 one_ne_zero
      · rw [Nat.add_zero];exact filter_subset _ _
      · intro a ha
        rw [mul_one]
        exact ((bad_spec h (hf.bound hb)).mp ha).2
    · exact old

end BitRace.PlusTrace.Step
