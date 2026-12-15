import BitRace.Replay.AtomOrder

/-! A quota known before the search. There is no dependence on
the distribution of the missing prime positions. -/
namespace BitRace.ShortSeeds.Atoms
open EF.Criterion.Smooth Finset
variable {n H N k : ℕ}

def quota (b k : ℕ) := 2*k-1+((k+1)*base b+1)/2

theorem sufficient (hn : 2 ≤ n) (hb : 131072 ≤ n.size)
    (hh : H = cutoff n.size) (hk : k = slots n H) (sel : quota n.size k ≤ N) :
    Enough n H k N := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Fourth.Scale.digit_control hb hh rfl
  obtain ⟨fit,hi,low,up⟩ := Fourth.Scale.slot_range hn rfl h₁ rfl h₂ h₃ h₄ hk
  have diff := (Fourth.Scale.scale_fit hb hh rfl (population h₁) up).2
  have quota_fit : (k+1)*base n.size ≤ 2*(N-k+1-k) := by unfold quota at sel;omega
  have m := many_subsets quota_fit
  have m' := m.trans (Nat.choose_le_choose _ (Nat.sub_le _ _))
  have bound := gain diff rfl (by omega) low
  rw [pow_mul] at hi
  rw [sq (base n.size ^ k)] at bound
  exact ⟨fit,hi.trans_lt (Nat.pow_lt_pow_left (bound.trans_le (Nat.mul_le_mul m' m))
    (by decide))⟩

theorem available (hn : 2 ≤ n) (hb : 131072 ≤ n.size)
    (hh : H = cutoff n.size) (hk : k = slots n H) :
    quota n.size k ≤ (pool H).card := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Fourth.Scale.digit_control hb hh rfl
  obtain ⟨_,_,low,up⟩ := Fourth.Scale.slot_range hn rfl h₁ rfl h₂ h₃ h₄ hk
  have quota_fit := (Fourth.Scale.scale_fit hb hh rfl (population h₁) up).1
  have one : 0 < base n.size := by unfold base;omega
  have pos : 0 < (k+1)*base n.size := Nat.mul_pos (by omega) one
  have clear : k ≤ (pool H).card := by omega
  have more : k ≤ (pool H).card-k+1 := by omega
  unfold quota
  omega

theorem chosen (hn : 2 ≤ n) (hb : 131072 ≤ n.size)
    (hh : H = cutoff n.size) (hk : k = slots n H) :
    ∃ S : Finset ℕ, S ⊆ pool H ∧ S.card = quota n.size k ∧ Suitable S H ∧ Enough n H k S.card := by
  obtain ⟨s,sub,eq⟩ := exists_subset_card_eq (available hn hb hh hk)
  exact ⟨s,sub,eq,primes sub,sufficient hn hb hh hk eq.ge⟩

end BitRace.ShortSeeds.Atoms



/-! An atom may be recovered by dividing two existing labels. No
inverse is computed by the relation test. Choosing the endpoints is
part of the candidate, not an oracle. -/
namespace BitRace.ShortSeeds.Atoms
open BitRace.Offset.Ratio Finset

variable {I : Type} [Fintype I] [DecidableEq I] {S : Finset ℕ} {H k n F : ℕ}
    {x : Option I → ℕ} {E : I → Row I} {i j : I}

abbrev Links (I : Type) := ℕ → Option I × Option I

def Access (n : ℕ) (x : Option I → ℕ) (S : Finset ℕ) (link : Links I) :=
  ∀ a ∈ S, x (link a).1 ≡ a*x (link a).2 [MOD n]

theorem supports (hn : 2 ≤ n) (rows : Offset.Ratio.Valid n x E) (ref : x none = 1)
    (pivot : Pivot (mat E) i (Relations.basis j))
    (dvd : (mat E).det.natAbs ∣ n-1) {link : Links I} (gets : Access n x S link) :
    ∃ g : ZMod n, g^(n-1) = 1 ∧ Supports g S := by
  let : NeZero n := ⟨by omega⟩
  have rel := Offset.Ratio.reduce rows (dvd_refl n)
  let g := relative rows (dvd_refl n) j
  have eq : g^(n-1) = 1 := orderOf_dvd_iff_pow_eq_one.mp ((Relations.order_divides rel j).trans dvd)
  have law : (g:ZMod n)^(n-1) = 1 := by rw [← Units.val_pow_eq_pow_val,eq,Units.val_one]
  have mem (z : Option I) : member (g:ZMod n) (x z) := by
    cases z with
    | none => rw [ref,Nat.cast_one];exact ⟨0,pow_zero _⟩
    | some k =>
      obtain ⟨a,ha⟩ := Column.generates rel pivot k
      exact ⟨a,by rw [← Units.val_pow_eq_pow_val,show g^a = _ from ha,
        Column.project_value rows ref]⟩
  refine ⟨g,law,?_⟩
  intro a ha
  apply (reversible (by omega : 0 < n-1) law (mem (link a).2) _).mp
  rw [← Nat.cast_mul,← (ZMod.natCast_eq_natCast_iff _ _ _).mpr (gets a ha)]
  exact mem _

theorem combined (hn : 2 ≤ n) (size : n ≤ F^4) (rows : Offset.Ratio.Valid n x E)
    (ref : x none = 1) (pivot : Pivot (mat E) i (Relations.basis j))
    (fac : F ∣ (mat E).det.natAbs) (dvd : (mat E).det.natAbs ∣ n-1)
    (hit : Column.Detect n F x E i) {link : Links I} (gets : Access n x S link)
    (suit : Suitable S H) (room : Enough n H k S.card) : n.Prime := by
  obtain ⟨g,eq,data⟩ := supports hn rows ref pivot dvd gets
  have pos := Nat.pos_of_dvd_of_pos dvd (by omega : 0 < n-1)
  exact prime hn eq data suit room (Column.force rows ref pos pivot fac hit) size

/-- The stopping rule uses only ordinary integer inequalities.
The large uniform case can use the quota instead of binomials. -/
def check (n F H k : ℕ) (x : Option I → ℕ) (E : I → Row I) (i j : I)
    (S : Finset ℕ) (link : Links I) : Bool :=
  let D := (mat E).det.natAbs
  let C := (mat E).adjugate
  let N := S.card
  (decide (2 ≤ n ∧ n ≤ F^4 ∧ F ∣ D ∧ D ∣ n-1 ∧ D.Coprime (C j i).natAbs ∧
    x none = 1 ∧ n.Coprime (∏ k, x k)) &&
   decide (∀ t, x (E t).a*x (E t).b ≡ x (E t).c*x (E t).e [MOD n])) &&
  (decide (∀ p ∈ F.primeFactors, ∃ k, n.Coprime (x (some k)-1) ∧ D/p ∣ (C k i).natAbs) &&
   (decide (H^(k+k) < n ∧ n < ((N.choose k)*((N-k).choose k))^2) &&
    (decide (∀ a ∈ S, x (link a).1 ≡ a*x (link a).2 [MOD n]) &&
      decide ((∀ a ∈ S, 1 < a ∧ a ≤ H) ∧ ∀ a ∈ S, a.Coprime (EF.Criterion.Smooth.amount (S.erase a))))))

theorem checked {link : Links I} (yes : check n F H k x E i j S link = true) : n.Prime := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨hn,size,part,dv,cop,one,units⟩,rows⟩,hit,room,gets,suit⟩ := yes
  have valid : Offset.Ratio.Valid n x E :=
    ⟨fun a => ((Nat.coprime_prod_right_iff.mp units) a (mem_univ _)).symm,rows⟩
  have pivot : Pivot (mat E) i (Relations.basis j) := by
    change (mat E).det.natAbs.Coprime (Column.swapRow (mat E) i j).det.natAbs
    rwa [Column.row_value]
  exact combined hn size valid one pivot part dv hit gets suit room

end BitRace.ShortSeeds.Atoms
