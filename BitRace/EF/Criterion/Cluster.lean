import BitRace.EF.Criterion.Lift

/-! 以整段素数幂为叶子的分治求阶。不同叶子仍然允许出现相同素数。 -/

namespace BitRace.EF.Criterion.Shared.Cluster

open LargeOrder Binary

inductive Batch where
  | run (q s : ℕ)
  | fork (L R : Batch)

def valueOf : Batch → ℕ
  | .run q s => q^(s+1)
  | .fork L R => valueOf L * valueOf R

def certified : Batch → Prop
  | .run q _ => q.Prime
  | .fork L R => certified L ∧ certified R

def height : Batch → ℕ
  | .run _ _ => 0
  | .fork L R => max (height L) (height R) + 1

def countOf : Batch → ℕ
  | .run _ _ => 1
  | .fork L R => countOf L + countOf R

def descend (n x : ℕ) (known : Bool) : Batch → Result
  | .run q s => climb n x q known s
  | .fork L R =>
    if x = 1 then done else
    let y := compute n x (valueOf R)
    let l := descend n y.1 known L
    if l.ok then
      let z := compute n x l.e
      let r := descend n z.1 true R
      join n y.2 z.2 l r
    else lose (y.2+l.powers)

variable {L R T : Batch} {n a : ℕ} {k : Bool}

theorem positive (hT : certified T) : 0 < valueOf T := by
  induction T with
  | run q s => exact pow_pos (show q.Prime from hT).pos _
  | fork L R ih jh => exact Nat.mul_pos (ih hT.1) (jh hT.2)

theorem descend_good (hT : certified T) (hn : 1 < n) (ha : 0 < a)
    (h : k = true → a^(valueOf T) ≡ 1 [MOD n]) :
    Good n a (valueOf T) (descend n (a%n) k T) := by
  induction T generalizing a k with
  | run q s => exact climb_good hn ha hT h
  | fork L R ih jh =>
    rw [descend,valueOf]
    split
    next h₁ => exact trivial_result hn h₁ _
    have hl := ih hT.1 (a := a^valueOf R) (k := k) (by positivity) (by
      intro hh
      rw [← pow_mul,mul_comm]
      exact h hh)
    simp only [value,← Nat.pow_mod]
    split
    next hv =>
      exact good_join hl hv (jh hT.2 (by positivity) (fun _ => right_known (hl.2.2 hv))) _ _
    next hv =>
      have hf : ¬ a^(valueOf L * valueOf R) ≡ 1 [MOD n] := by
        rw [mul_comm,pow_mul]
        exact fun ht => hv (hl.2.1.mpr ht)
      exact ⟨one_dvd _,by simp [lose,hf],by simp [lose]⟩

theorem log_run {q : ℕ} (hq : 0 < q) (s : ℕ) :
    s*q.log2 ≤ (q^s).log2 := by
  induction s with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,add_mul,one_mul]
    exact (Nat.add_le_add_right ih _).trans (log_mul (by positivity) hq)

structure Cost (T : Batch) (k : Bool) (v : Result) : Prop where
  index : v.e ∣ valueOf T
  powers : v.powers ≤ 2*(valueOf T).log2*(height T + 1)
  products : v.products + 1 ≤ countOf T
  cover : k = false → v.e ≤ 2^v.powers

theorem count_pos (T : Batch) : 0 < countOf T := by
  induction T with
  | run q s => exact Nat.one_pos
  | fork L R ih jh => rw [countOf]; omega

theorem cheap_done (T : Batch) (k : Bool) : Cost T k done :=
  ⟨one_dvd _,Nat.zero_le _,count_pos T,fun _ => le_refl 1⟩

theorem descend_cost (h : certified T) (n x : ℕ) (k : Bool) :
    Cost T k (descend n x k T) := by
  induction T generalizing x k with
  | run q s =>
    obtain ⟨hp,hc,hd,he⟩ := climb_cost n x q s k
    rw [descend]
    refine ⟨hd,?_,by rw [hc,countOf],he⟩
    rw [valueOf,height,zero_add,mul_one]
    have ht := log_run (show q.Prime from h).pos (s+1)
    nlinarith only [hp,ht,Nat.mul_le_mul_left (s+1) (calls_le (le_refl q))]
  | fork L R ih jh =>
    let y := compute n x (valueOf R)
    let l := descend n y.1 k L
    let z := compute n x l.e
    let r := descend n z.1 true R
    have hi : Cost L k l := ih h.1 _ _
    have hj : Cost R true r := jh h.2 _ _
    have he := Nat.le_of_dvd (positive h.1) hi.index
    have hd := log_mul (positive h.1) (positive h.2)
    let D := max (height L) (height R)
    have hi' := hi.powers.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (show height L ≤ D from le_max_left _ _) 1))
    have hj' := hj.powers.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (show height R ≤ D from le_max_right _ _) 1))
    have hlow (hk : k = false) : l.e ≤ 2^l.powers := hi.cover hk
    have hs : y.2 + l.powers + z.2 + r.powers ≤
        2*(valueOf L*valueOf R).log2*(D+1+1) := by
      unfold y z
      rw [count,count]
      nlinarith only [calls_le (le_refl (valueOf R)),calls_le he, hi', hj',hd,
        Nat.mul_le_mul_right D hd]
    rw [descend]
    split
    · exact cheap_done _ _
    dsimp only
    split
    · change Cost (Batch.fork L R) k (join n y.2 z.2 l r)
      refine ⟨mul_dvd_mul hi.index hj.index,hs,?_,fun hk => ?_⟩
      · simp only [join,countOf]
        have := hi.products
        have := hj.products
        omega
      · have hr := Nat.le_of_dvd (positive h.2) hj.index
        have hy : y.2 = calls (valueOf R) := count _ _ _
        apply (Nat.mul_le_mul (hlow hk) (hr.trans (calls_cover _))).trans
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        simp only [join,hy]
        omega
    · refine ⟨one_dvd _,?_,count_pos _,fun _ => Nat.one_le_pow _ _ (by decide)⟩
      exact le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hs

def checkBatch (n a : ℕ) (T : Batch) :=
  checkWith n a (fun _ => descend n a false T)

theorem checkBatch_spec (hT : certified T) (hd : valueOf T = n-1) (a : ℕ) :
    checkBatch n a T = LargeOrder.test n a ∧
      (checkBatch n a T = true → n.size ≤ 3*(descend n a false T).powers) := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [test_iff,checkBatch,checkWith_iff (dvd_of_eq hd),hd]
    · exact ⟨And.left,fun h => ⟨h,fermat h⟩⟩
    intro ha ha'
    simpa only [Nat.mod_eq_of_lt ha'] using
      descend_good hT (by omega : 1 < n) ha (k := false) (by simp)
  · intro h
    have hs : n < (descend n a false T).e^3 := by
      unfold checkBatch checkWith at h
      split at h
      · exact (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2).1
      · contradiction
    apply Nat.size_le.mpr
    rw [mul_comm 3,pow_mul]
    exact hs.trans_le (Nat.pow_le_pow_left ((descend_cost hT n a false).cover rfl) 3)

end BitRace.EF.Criterion.Shared.Cluster
