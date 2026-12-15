import RaceSoloPack

/-! 在 Q³>n 时，选择出的位长至多为 32(b.size+4)²，b 为输入位长。
    深度搜索只对位长作比较。 -/
namespace BitRace.PlusTrace.Solo
variable {b n : ℕ} {c : Job}

def level (b e : ℕ) := Nat.findGreatest (fun s => gate b e s=true) b.size
def best (n : ℕ) (c : Job) :=
  let s := level n.size c.E.size
  if gate n.size c.E.size s then min (width n c) (word n.size s)
  else width n c

theorem best_le (n : ℕ) (c : Job) : best n c ≤ width n c := by
  simp only [best];split <;> omega

theorem best_pos (h : Valid n c) (hb : 36≤n.size) : 0<best n c := by
  have hw := width_pos h hb
  simp only [best]
  split
  next hg => exact lt_min hw (word_pos hg)
  · exact hw

theorem best_rate [Fact n.Prime] (h : Valid n c) (hb : 36≤n.size) (hs : 16*n.size≤c.Q) :
    scale n*(bad n c (2^best n c)).card ≤ 2^best n c := by
  simp only [best]
  split
  next hg =>
    rcases le_total (width n c) (word n.size (level n.size c.E.size)) with he|he
    · rw [min_eq_left he];exact single h hs hb
    · rw [min_eq_right he];exact packed h hg (lower hb)
  · exact single h hs hb

theorem candidate {e s : ℕ} (he : e≤2*((b+2)/3)) (hs : s≤b.size)
    (hw : 8*tax b^2 ≤ word b s) : gate b e s=true := by
  have ha : 3*(tax b+2*tax b*s)+6 ≤ word b s := by
    unfold tax at hw ⊢
    nlinarith
  have hk : 0<(2:ℕ)^s := by positivity
  have hu : b-1<(word b s+1)*2^s := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have hv := Nat.mul_le_mul_right (2^s) ha
  rw [add_mul, mul_assoc] at hv
  rw [add_mul,one_mul] at hu
  rw [gate,decide_eq_true_eq]
  omega

theorem polylog (h : Valid n c) (hq : n<c.Q^3) (hs : 16*n.size≤c.Q) :
    best n c ≤ 32*tax n.size^2 := by
  let b := n.size
  let g := 16*tax b^2
  have h₀ : best n c ≤ b-1 := (best_le _ _).trans (width_le h hs)
  change best n c ≤ 32*tax b^2
  by_cases hb : b-1≤g
  · unfold g at hb;omega
  let s := (b-1).size-g.size
  have hg : 0<g := by unfold g tax;positivity
  have hi := Nat.size_le_size (le_of_not_ge hb)
  have hm : s+g.size=(b-1).size := Nat.sub_add_cancel hi
  have hl : s ≤ b.size := (Nat.sub_le _ _).trans (Nat.size_le_size (Nat.sub_le _ _))
  have hp : 0<(2:ℕ)^s := by positivity
  have hj : 0<g.size := Nat.size_pos.mpr hg
  have hu : word b s < 2^g.size := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [mul_comm,←pow_add,hm];exact Nat.lt_size_self _
  have ht : 2^(g.size-1) ≤ word b s := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm,←pow_add]
    exact Nat.lt_size.mp (by omega)
  have hh := Nat.lt_size_self g
  have hx : 2^g.size=2^(g.size-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel hj]
  have hd : 2^(g.size-1) ≤ g := Nat.lt_size.mp (by omega)
  have hiw : 8*tax b^2 ≤ word b s := by have : g=16*tax b^2 := rfl;omega
  have he : c.E.size ≤ 2*((b+2)/3) := Nat.size_le.mpr (bits h hq)
  have hf := candidate he hl hiw
  have hm' : s ≤ level b c.E.size := Nat.le_findGreatest (P:=fun i => gate b c.E.size i=true) hl hf
  have hy : gate b c.E.size (level b c.E.size)=true :=
    Nat.findGreatest_spec (P:=fun i => gate b c.E.size i=true) hl hf
  have hm'' : word b (level b c.E.size) ≤ word b s := by
    apply Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hm') hp
  simp only [best,show n.size=b from rfl,hy,ite_true]
  apply (min_le_right _ _).trans
  have : g=16*tax b^2 := rfl
  omega

end BitRace.PlusTrace.Solo
