import BitRace.Replay.OctantRoom

/-! 一次选中的完整价格。晚失败只需满足带有固定加性误差的原核验期限。
    未到达的字不执行门禁，也不会凭空再交一份判据费用。 -/

namespace BitRace.Octant.Trial

open Replay BitRace.Dispatch EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Finset
variable {S : Type} {K M n p s k c : ℕ} {e : Lane K ≃ Column (MulDigit.width K)}
    {hk : 6 ≤ K} {f : Target K} (T : Trial e hk f M S)

def WinLimit (p s : ℕ) := ∀ z, reached K M p z → pick f p z = true →
  T.yes p z = true → T.steps p z ≤ s

def MissDue (p c : ℕ) := ∀ z, reached K M p z → pick f p z = true →
  T.yes p z = false → fixed K p.size+T.steps p z+9 ≤ CM.V p.size+c+WordScan.width p.size

def AllowLate (p : ℕ) :=
  (T.Risk p 128 ∧ T.WinLimit p (27*p.size^2/50)) ∨
  (T.Risk p (2*p.size) ∧ T.WinLimit p (53*p.size^2/90))

theorem due_of_miss (large : 16384 ≤ K) (big : 8*K ≤ M) (hb : M ≤ p.size)
    (ok : T.AllowLate p) (late : T.MissDue p c) : T.Due p c := by
  intro z hit sel
  cases eq : T.yes p z
  · exact late z hit sel eq
  have hi : T.steps p z ≤ 53*p.size^2/90 := by
    rcases ok with ⟨_,win⟩|⟨_,win⟩
    · have := win z hit sel eq
      omega
    · exact win z hit sel eq
  exact (Delayed.cap (by omega) (tight large (big.trans hb)) hi).trans (by omega)

theorem profit (large : 16384 ≤ K) (big : 8*K ≤ M) (hp : p.Prime) (hb : M ≤ p.size)
    (hc : c ≤ p.size) (late : T.MissDue p c)
    (risk : T.Risk p k) (win : T.WinLimit p s) (money : Delayed.Window p.size (fixed K p.size) k s) :
    (((T.job large big).core large big).tree p).Pays p.size := by
  let J := T.job large big
  let C := J.core large big
  let t := C.tree p
  let A := chosen f p t
  have sub : A ⊆ t.leaves := filter_subset _ _
  have portion := eighth f p (by unfold WordScan.width;omega : 3 ≤ WordScan.width p.size) (C.leaf p)
  have odd := Job.no_even_prime hp (by omega)
  refine Delayed.pays sub portion (T.loss large big hb risk) ?_ ?_ ?_ money
  · intro z hz accept
    obtain ⟨mem,picked⟩ := mem_filter.mp hz
    have len := (C.leaf p z).mp mem
    obtain ⟨reached,yes⟩ := (J.core_yes large big hb len).mp
      (((C.spec p z len).2).symm.trans accept)
    have hit : T.yes p z = true := by simpa only [J,job,picked,↓reduceIte] using yes
    have := win z reached picked hit
    rw [J.exact_cost large big hb odd len,Job.charged]
    simp only [J,job,picked,reached.2.2.2,Bool.false_eq_true,↓reduceIte]
    omega
  · intro z hz reject
    obtain ⟨mem,picked⟩ := mem_filter.mp hz
    have len := (C.leaf p z).mp mem
    rw [J.exact_cost large big hb odd len,Job.charged]
    have cap := Delayed.all (by omega : 131072≤p.size) hc
    split
    · have := tight large (big.trans hb)
      have := (Delayed.low (by omega : 131072≤p.size)).1
      omega
    next clear =>
      have live : reached K M p z := ⟨hb,odd,len,Bool.eq_false_iff.mpr clear⟩
      have no : T.yes p z=false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have hit : J.yes p z=true := by simp only [J,job,picked,yes,↓reduceIte]
        exact reject (((C.spec p z len).2).trans ((J.core_yes large big hb len).mpr ⟨live,hit⟩))
      have := late z live picked no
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

theorem pays_late (large : 16384 ≤ K) (big : 8*K ≤ M) (hp : p.Prime) (hb : M ≤ p.size)
    (hc : c ≤ p.size) (ok : T.AllowLate p) (late : T.MissDue p c) :
    (((T.job large big).core large big).tree p).Pays p.size := by
  rcases ok with ⟨risk,win⟩|⟨risk,win⟩
  · exact T.profit large big hp hb hc late risk win (Delayed.constant (by omega) (tight large (big.trans hb)))
  · exact T.profit large big hp hb hc late risk win (Delayed.rare (by omega) (tight large (big.trans hb)))

end BitRace.Octant.Trial
