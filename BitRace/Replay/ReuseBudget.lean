import BitRace.Replay.ReuseScan

/-! The authentication list never repeats and contains no 2.
These statements hold on composites and malformed factor streams too. -/
namespace BitRace.ShortOrder.Prefix.Reuse
open EF.Criterion EF.Criterion.LargeOrder

variable {n a e f c q : ℕ} {seen : Bool} {l : List ℕ} {auth : ℕ → Bool}

structure Budget (f k : ℕ) (r : Report) : Prop where
  none : r.gcd = Option.none
  unique : r.certify.Nodup
  fresh : ∀ q ∈ r.certify, q ≠ 2 ∧ ¬ q ∣ f
  maxPow : r.powers.length ≤ k

theorem empty (f k : ℕ) : Budget f k reject := by
  constructor <;> simp [reject]

theorem shrink {k m : ℕ} {r : Report} (b : Budget (f*q) k r) (le : k ≤ m) :
    Budget f m r := by
  refine ⟨b.none,b.unique,?_,b.maxPow.trans le⟩
  intro d mem
  have h := b.fresh d mem
  exact ⟨h.1,fun dv => h.2 (dvd_mul_of_dvd_left dv q)⟩

theorem charge {k : ℕ} {r : Report} (b : Budget f k r) (x : ℕ) :
    Budget f (k+1) (withPower x r) := by
  exact ⟨b.none,b.unique,b.fresh,Nat.succ_le_succ b.maxPow⟩

theorem add_check {k : ℕ} {r : Report} (b : Budget (f*q) k r)
    (ne : q ≠ 2) (new : ¬ q ∣ f) : Budget f k (withCheck q r) := by
  have notin : q ∉ r.certify := fun h => (b.fresh q h).2 (dvd_mul_left _ _)
  refine ⟨b.none,List.nodup_cons.mpr ⟨notin,b.unique⟩,?_,b.maxPow⟩
  intro j h
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨ne,new⟩
  · exact (shrink b le_rfl).fresh j h

theorem retain_budget {k v : ℕ} {next : Unit → Report} (new : ¬ q ∣ f)
    (b : Budget (f*q) k (next ())) :
    Budget f (k+extra seen) (retain auth n q v seen next) := by
  unfold retain
  split
  · split
    · exact shrink b (by omega)
    · exact empty _ _
  next ne =>
    apply add_check _ ne new
    split
    · split
      next yes => simpa [extra,yes] using b
      next no =>
        rw [extra,ite_eq_right no]
        apply charge
        split
        · exact b
        · exact empty _ _
    · exact empty _ _

theorem budget (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) (e f c : ℕ) (seen : Bool) :
    Budget f (l.length+extra seen) (scan auth n a l e f c seen) := by
  induction l generalizing e f c seen with
  | nil =>
    rw [scan]
    split
    · exact empty _ _
    split
    · constructor <;> simp
    · split <;> exact empty _ _
  | cons q l ih =>
    rw [scan]
    split
    · exact empty _ _
    split
    · constructor <;> simp
    split
    case isFalse => exact empty _ _
    dsimp only
    split
    case isFalse => exact empty _ _
    split
    · exact shrink (ih e (f*q) c seen) (by simp)
    next new =>
      rw [List.length_cons, show l.length+1+extra seen = (l.length+extra seen)+1 by omega]
      apply charge
      split
      · have b := ih (e/q) f c true
        simp [extra] at b
        exact ⟨b.none,b.unique,b.fresh,b.maxPow.trans (by omega)⟩
      · apply retain_budget new
        simpa [extra] using ih e (f*q) (accumulate n c (Binary.compute n a (e/q)).1) true

theorem test_budget (auth : ℕ → Bool) (n a : ℕ) (l : List ℕ) :
    Budget 1 (l.length+1) (test auth n a l) := by
  rw [test]
  split
  · simpa [extra] using budget auth n a l (n-1) 1 1 false
  · exact empty _ _

theorem jump {rest : List ℕ} (ne : c ≠ 0) (small : ¬ Long n f) (large : Long n e)
    (ok : 2 ≤ q ∧ q ∣ e ∧ f ∣ e/q) (old : q ∣ f) :
    scan auth n a (q::rest) e f c seen = scan auth n a rest e (f*q) c seen := by
  rw [scan,ite_eq_right ne,ite_eq_right small,ite_eq_left large]
  simp [ok.1,ok.2.1,ok.2.2,old]

end BitRace.ShortOrder.Prefix.Reuse
