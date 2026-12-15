import BitRace.Replay.Composite.CountGap

/-! 在九轨原帧上计数。两条工作轨初值为零，每一趟仅留下每对标记中的后一个。 -/
namespace BitRace.Replay.Composite.CountGap

open Radix Radix.Pre Columns BitRace.Replay.Composite.Affine
noncomputable section

abbrev Cell := Row (Fintype.card R)
abbrev Frame := List Cell
abbrev Flag := Bool × Bool

def val (d : Bool) : ℕ := if d then 1 else 0

/-- 第一位记录奇偶，第二位记录是否已有一对。 -/
def tag (a : ℕ) : Flag := (decide (a%2 = 1), decide (2 ≤ a))
def emit (s : Flag) (d : Bool) := s.1 && d
def inc (s : Flag) (d : Bool) : Flag := (xor s.1 d,s.2 || emit s d)

theorem bump (a : ℕ) (d : Bool) :
    inc (tag a) d = tag (a + val d) ∧
    (a + val d)/2 = a/2 + val (emit (tag a) d) := by
  cases d
  · simp [val,inc,emit]
  · by_cases ho : a%2 = 1 <;> by_cases hl : 2 ≤ a
    all_goals
      have h₁ : (a+1)%2 = 1 ↔ ¬ a%2 = 1 := by omega
      have h₂ : 2 ≤ a+1 ↔ 2 ≤ a ∨ a%2 = 1 := by omega
      simp [val,inc,tag,emit,h₁,h₂,ho,hl]
      omega

def read (r : Cell) := (book R).symm r
def put (r : Cell) (x y : Bool) : Cell := book R fun
  | some .s => x
  | some .p => y
  | t => read r t

def clean (r : Cell) := put r false false
def erase (rs : Frame) := rs.map clean

def marked (i : Reg) : Frame → ℕ
  | [] => 0
  | r::rs => val (read r (some i)) + marked i rs

theorem same (r : Cell) (a b : Bool) : clean (put r a b) = clean r := by
  apply congrArg (book R)
  funext t
  rcases t with _|t
  · simp [read,put]
  cases t <;> simp [read,put]

theorem clean_of_empty (r : Cell) (hs : val (read r (some .s)) = 0)
    (hp : val (read r (some .p)) = 0) : clean r = r := by
  rw [← (book R).apply_symm_apply r] at *
  simp only [read,Equiv.symm_apply_apply,val,ite_eq_right_iff] at hs hp
  apply congrArg (book R)
  funext t
  rcases t with _|t
  · simp [read]
  cases t <;> simp [read] <;> apply Bool.eq_false_iff.mpr <;> intro e <;> first | exact Nat.one_ne_zero (hs e) | exact Nat.one_ne_zero (hp e)

theorem emptied (rs : Frame) (hs : marked .s rs = 0) (hp : marked .p rs = 0) :
    erase rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [marked,Nat.add_eq_zero_iff] at hs hp
    exact congrArg₂ List.cons (clean_of_empty r hs.1 hp.1) (ih hs.2 hp.2)

inductive Phase
  | probe (a b : GapCheck.Mode)
  | seed (before : Bool) (k : Flag)
  | thin (allow win : Bool) (a b : Flag)
  deriving Fintype

def initial : Phase := .probe (.seek true) (.seek false)

def prepare (b : Bool) (r : Cell) := b && !(read r (some .f))

def run : Rule Phase (Fintype.card R)
  | .probe a b,r =>
    let advance s := GapCheck.advance s (read r none) (read r (some .u))
    (.probe (advance a) (advance b),r)
  | .seed before s,r =>
    let d := prepare before r
    (.seed d (inc s d), put r (read r none) d)
  | .thin ok w s t,r =>
    let a := read r (some .s)
    let b := read r (some .p)
    (.thin ok w (inc s a) (inc t b),put r (emit s a) (emit t b))

theorem thin_scan (rs : Frame) (ok w : Bool) (a b : ℕ) :
    ∃ ys, walk run (.thin ok w (tag a) (tag b)) rs =
        (.thin ok w (tag (a+marked .s rs)) (tag (b+marked .p rs)),ys) ∧
      erase ys = erase rs ∧
      (a+marked .s rs)/2 = a/2 + marked .s ys ∧
      (b+marked .p rs)/2 = b/2 + marked .p ys := by
  induction rs generalizing a b with
  | nil => exact ⟨[],rfl,rfl,rfl,rfl⟩
  | cons r rs ih =>
    let x := read r (some .s)
    let y := read r (some .p)
    obtain ⟨ys,hs,he,ha,hb⟩ := ih (a+val x) (b+val y)
    obtain ⟨xa,ea⟩ := bump a x
    obtain ⟨xb,eb⟩ := bump b y
    let z := put r (emit (tag a) x) (emit (tag b) y)
    have hz : run (.thin ok w (tag a) (tag b)) r =
        (.thin ok w (tag (a+val x)) (tag (b+val y)),z) := by rw [← xa,← xb]; rfl
    refine ⟨z::ys,?_,congrArg₂ List.cons (same _ _ _) he,?_,?_⟩
    · simp only [walk,hz,hs,marked,← add_assoc]; rfl
    · rw [marked,marked,← add_assoc,ha,ea,add_assoc]
      simp [z,read,put]
    · rw [marked,marked,← add_assoc,hb,eb,add_assoc]
      simp [z,read,put]

def dots : Frame → ℕ
  | [] => 0
  | r::rs => val (read r none) + dots rs

def lead : Bool → Frame → ℕ
  | _,[] => 0
  | b,r::rs => val (prepare b r) + lead (prepare b r) rs

theorem seed_scan (rs : Frame) (b : Bool) (i : ℕ) :
    ∃ d ys, walk run (.seed b (tag i)) rs = (.seed d (tag (i + lead b rs)),ys) ∧
      erase ys = erase rs ∧ marked .s ys = dots rs ∧ marked .p ys = lead b rs := by
  induction rs generalizing b i with
  | nil => exact ⟨b,[],rfl,rfl,rfl,rfl⟩
  | cons r rs ih =>
    let x := prepare b r
    let z := put r (read r none) x
    obtain ⟨d,ys,hs,he,ha,hb⟩ := ih x (i+val x)
    have hz : run (.seed b (tag i)) r = (.seed x (tag (i+val x)),z) := by
      rw [← (bump i x).1]; rfl
    refine ⟨d,z::ys,?_,congrArg₂ List.cons (same _ _ _) he,?_,?_⟩
    · simp only [walk,hz,hs,lead,← add_assoc]; rfl
    · simp [marked,ha,dots,z,read,put]
    · rw [marked,hb,lead]; simp [z,read,put,x]

end
end BitRace.Replay.Composite.CountGap
