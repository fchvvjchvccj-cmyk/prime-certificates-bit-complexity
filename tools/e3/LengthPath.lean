import tools.e3.LengthWalk

/-! 从二开始枚举候选。每次试加都计一次往返，命中就停。 -/
namespace BitRace.Replay.Composite.LengthGate

open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch
open ShapeTest.Power
variable {b d r s j k i n : ℕ} {x y : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

abbrev Mode := Option Bool
abbrev Stage := Mode ⊕ Bool
def boot : Mode := none
def inc : Mode := some true
def add : Mode := some false
def grow (m : Mode) := m.getD true

def after (m : Mode) (z : Sign) : Stage :=
  match m,z with
  | none,_ => .inl inc
  | some f,.same => .inr (!f)
  | some _,.less => .inl add
  | some _,.more => .inl inc

def nextD (m : Mode) (d : ℕ) := if grow m then d+1 else d
def nextR (m : Mode) (d r : ℕ) := if grow m then d+1 else d+r
def dest (m : Mode) (b d r : ℕ) := after m (order (nextR m d r) b .same)

inductive Path (b : ℕ) : Stage → ℕ → ℕ → Bool → ℕ → ℕ → Prop where
  | done {y : Bool} {d r : ℕ} : Path b (.inr y) d r y d 0
  | step {m : Mode} {d r : ℕ} {y : Bool} {i j : ℕ} (hd : d < b) (hr : grow m = true ∨ r < b)
      (tail : Path b (dest m b d r) (nextD m d) (nextR m d r) y i j) :
      Path b (.inl m) d r y i (j+1)

def valid (b : ℕ) (y : Bool) (i : ℕ) :=
  i ≤ b ∧ (y = true ↔ ¬b.Prime) ∧ (y = false → i = b)

def finish (b : ℕ) (p : Stage) (d r budget : ℕ) :=
  ∃ y i j, Path b p d r y i j ∧ valid b y i ∧ j ≤ budget

theorem forward {m : Mode} (hd : d < b) (hr : grow m = true ∨ r < b)
    (tail : finish b (dest m b d r) (nextD m d) (nextR m d r) k) :
    finish b (.inl m) d r (k+1) := by
  obtain ⟨y,i,j,p,h,e⟩ := tail
  exact ⟨y,i,j+1,.step hd hr p,h,by omega⟩

theorem multiples (hd : 2 ≤ d) (h : d < b)
    (cont : ¬d ∣ b → ∀ r, finish b (.inl inc) d r i)
    (fuel k : ℕ) (small : d*k < b) (e : b/d+1 ≤ k+fuel) :
    finish b (.inl add) d (d*k) (i+fuel) := by
  induction fuel generalizing k with
  | zero =>
    have := (Nat.le_div_iff_mul_le (show 0 < d by omega)).mpr
      (show k*d ≤ b by rw [mul_comm];omega)
    omega
  | succ fuel ih =>
    apply forward h (.inr small)
    change finish b (after add (order (d+d*k) b .same)) d (d+d*k) _
    rw [show d+d*k = d*(k+1) by ring]
    unfold order
    split
    · exact ih _ (by assumption) (by omega)
    · split
      · suffices no : ¬d ∣ b by
          obtain ⟨y,i',j,p,w,a⟩ := cont no (d*(k+1))
          exact ⟨y,i',j,p,w,le_trans a (Nat.le_add_right _ _)⟩
        rintro ⟨a,rfl⟩
        by_cases c : a ≤ k
        · have := Nat.mul_le_mul_left d c; omega
        · have := Nat.mul_le_mul_left d (show k+1 ≤ a by omega); omega
      · have bad : ¬ b.Prime := by
          intro hp
          exact (Nat.prime_def_lt'.mp hp).2 d hd h ⟨k+1,by omega⟩
        exact ⟨true,d,0,.done,⟨by omega,by simp [bad],by simp⟩,Nat.zero_le _⟩

def harmonic (b n : ℕ) := ∑ i ∈ Finset.range n, b/(i+1)
def checked (b d : ℕ) := ∀ m, 2 ≤ m → m ≤ d → ¬m ∣ b

theorem trial (b fuel d r : ℕ) (pos : 1 ≤ d) (small : d < b)
    (e : d+fuel = b) (prior : checked b d) :
    finish b (.inl inc) d r (fuel + (harmonic b b - harmonic b d)) := by
  induction fuel generalizing d r with
  | zero => omega
  | succ fuel ih =>
    rw [Nat.succ_add]
    apply forward small (.inl rfl)
    change finish b (after inc (order (d+1) b .same)) (d+1) (d+1) _
    by_cases c : d+1 = b
    · have hp : b.Prime := Nat.prime_def_lt'.mpr
        ⟨by omega,fun m hm lt => prior m hm (by omega)⟩
      rw [c,show order b b .same = .same by simp [order]]
      exact ⟨false,b,0,.done,⟨le_rfl,by simp [hp],by simp⟩,Nat.zero_le _⟩
    · have lt : d+1 < b := by omega
      rw [show order (d+1) b .same = .less by simp [order,lt]]
      have hh : harmonic b (d+1) = harmonic b d + b/(d+1) := Finset.sum_range_succ _ _
      have le : harmonic b (d+1) ≤ harmonic b b :=
        Finset.sum_le_sum_of_subset (Finset.range_mono lt.le)
      let i := fuel + (harmonic b b - harmonic b (d+1))
      have cont (nd : ¬(d+1) ∣ b) (t : ℕ) : finish b (.inl inc) (d+1) t i := by
        apply ih _ _ (by omega) lt (by omega)
        intro m hm top
        by_cases c' : m = d+1
        · rwa [c']
        · exact prior m hm (by omega)
      have a := multiples (by omega) lt cont (b/(d+1)) 1 (by simpa using lt) (by omega)
      rw [mul_one,show i+b/(d+1)=fuel+(harmonic b b-harmonic b d) by unfold i;rw [hh] at le ⊢;have := Nat.zero_le (b/(d+1)); omega] at a
      exact a

end BitRace.Replay.Composite.LengthGate
