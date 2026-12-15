import CubicBarrier

/-! 用连续窗口和异周期差分确定性排除所有小周期之和。 -/
namespace BitRace.Triad
abbrev Seq3 := ℕ → ZMod 3

def Varies (f : Seq3) := ∃ i, f i ≠ f 0
def Diff (s : ℕ) (f : Seq3) : Seq3 := fun i => f (i+s)-f i

theorem periodMul {q : ℕ} {f : Seq3} (h : ∀ i, f (i+q)=f i) (m i : ℕ) :
    f (i+m*q)=f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,← add_assoc,h,ih]

theorem periodMod {q : ℕ} {f : Seq3} (h : ∀ i, f (i+q)=f i) (i : ℕ) :
    f (i%q)=f i := by
  have e := periodMul h (i/q) (i%q)
  rw [mul_comm,Nat.mod_add_div] at e
  exact e.symm

theorem diffVaries {q s : ℕ} {f : Seq3} (h : ∀ i, f (i+q)=f i)
    (three : ¬ 3 ∣ q) (cp : s.Coprime q) (v : Varies f) : Varies (Diff s f) := by
  by_contra no
  unfold Varies Diff at no
  push Not at no
  let c := f (0+s)-f 0
  have move (m : ℕ) : f (m*s)=f 0 + (m:ZMod 3)*c := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Nat.cast_succ]
      have e : f (m*s+s)-f (m*s)=c := no (m*s)
      linear_combination e + ih
  have z := move q
  rw [mul_comm,← zero_add (s*q),periodMul h] at z
  have nz : (q:ZMod 3)≠0 := fun e => three ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have cz : c=0 := (mul_eq_zero.mp (show (q:ZMod 3)*c=0 by linear_combination -z)).resolve_left nz
  obtain ⟨i,hi⟩ := v
  have qp : 0 < q := by by_contra! bad; apply three; simp [show q=0 by omega]
  have eq : s^q.totient ≡ 1 [MOD q] := Nat.ModEq.pow_totient cp
  have pos := Nat.totient_pos.mpr qp
  have rem : i*(s^(q.totient-1))*s ≡ i [MOD q] := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel pos]
    simpa using eq.mul_left i
  apply hi
  rw [← periodMod h i,← show _ % q = i%q from rem,periodMod h,move,cz,mul_zero,add_zero]

theorem windowDiff {q : ℕ} (L : List ℕ) (f : Seq3) (g : ℕ → Seq3)
    (qp : 0<q) (three : ¬ 3 ∣ q) (v : Varies f) (per : ∀ i, f (i+q)=f i)
    (cop : ∀ s ∈ L, s.Coprime q) (oth : ∀ s ∈ L, ∀ i, g s (i+s)=g s i) :
    ∃ i < q+L.sum, f i + (L.map (fun s => g s i)).sum ≠ 0 := by
  induction L generalizing f g with
  | nil =>
    obtain ⟨i,hi⟩ := v
    simp only [List.sum_nil,List.map_nil,add_zero]
    by_cases h : f 0=0
    · exact ⟨i%q,Nat.mod_lt _ qp,by rwa [periodMod per,← h]⟩
    exact ⟨0,qp,h⟩
  | cons s L ih =>
    have ps : ∀ i, Diff s f (i+q)=Diff s f i := by
      intro i
      simp only [Diff,show i+q+s=i+s+q by omega,per]
    obtain ⟨i,hi,ne⟩ := ih (Diff s f) (fun t => Diff s (g t))
      (diffVaries per three (cop s List.mem_cons_self) v) ps
      (fun t ht => cop t (List.mem_cons_of_mem _ ht)) (by
        intro t ht i
        have a := oth t (List.mem_cons_of_mem _ ht)
        simp only [Diff,show i+t+s=i+s+t by omega,a])
    by_contra! bad
    simp only [List.sum_cons,List.map_cons] at bad
    have a := bad i (by omega)
    have b := bad (i+s) (by omega)
    rw [oth s List.mem_cons_self] at b
    have sums : (L.map (fun t => Diff s (g t) i)).sum =
        (L.map (fun t => g t (i+s))).sum - (L.map (fun t => g t i)).sum := by
      suffices ∀ R : List ℕ, (R.map (fun t => Diff s (g t) i)).sum =
          (R.map (fun t => g t (i+s))).sum - (R.map (fun t => g t i)).sum from this L
      intro R
      induction R with
      | nil => simp
      | cons u R h =>
        simp only [List.map_cons,List.sum_cons,h]
        unfold Diff
        abel
    apply ne
    rw [sums]
    unfold Diff
    linear_combination b - a

end BitRace.Triad
