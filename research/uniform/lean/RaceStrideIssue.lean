import RaceStrideHistory

/-! 与原制证器逐字比较，连证书内容也相同。 -/
namespace BitRace.PlusTrace.Turn.History
open Turn.Order Solo

def collect (n : ℕ) (c : Job) (D l a : ℕ) : Option (List (ZMod n)) :=
  if 0<a ∧ a<n ∧ Cover.rows c.H n=false then
    let t := seed c.q D (Strip.binary (a:ZMod n) c.r) l
    if t.1=1 then none else chase c.q D c.s t.1 t.2
  else none

def draw (n : ℕ) (c : Job) (D l a : ℕ) : Option ℕ :=
  if hn : 0<n then
    letI : NeZero n := ⟨hn.ne'⟩
    ((collect n c D l a).bind fun A => A[l]?).map ZMod.val
  else none

theorem draw_eq (n : ℕ) (c : Job) (D l a : ℕ) (hj : c.j=l*D) :
    draw n c D l a=make n c D a := by
  unfold draw make
  split
  · unfold collect
    split
    · let v := Strip.binary (a:ZMod n) c.r
      have hr := (seeded c.q D v l).2
      have hx := hr 0 (Nat.zero_le _)
      simp only [List.getElem?_cons_zero,Option.some.injEq,Nat.sub_zero,←hj] at hx
      change (seed c.q D v l).1 = v^(c.q^c.j) at hx
      dsimp only
      rw [show Strip.binary (Strip.binary (a:ZMod n) c.r) (c.q^c.j) =
        (seed c.q D v l).1 by rw [Strip.binary_eq];exact hx.symm]
      split
      · rfl
      · rw [extract hr,Option.map_map,hx]
        simp only [Function.comp_def,recover_eq,v]
    · rfl
  · rfl

theorem count {n D l a : ℕ} {c : Job} {A : List (ZMod n)}
    (h : collect n c D l a=some A) (hd : 0<D) (hs : 0<c.s) :
    l+1 ≤ A.length ∧ A.length ≤ l+1+(c.s-1)/D := by
  unfold collect at h
  split at h
  · dsimp only at h
    split at h
    · contradiction
    next hx =>
      obtain ⟨k,hk,hl⟩ := depth h
      obtain ⟨_,ht,_⟩ := located hd hs hx hk
      rw [(seeded _ _ _ _).1] at hl
      have : k/D≤(c.s-1)/D := Nat.div_le_div_right (by omega)
      rw [hl]
      exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left this _⟩
  · contradiction

def issueLog (D n : ℕ) (z : Bits) : Option Bits :=
  if z.length=Step.width n then
    match Order.select n with
    | some c =>
      let a := Duo.read z+1
      let w := block D n
      (if w ∣ c.j then draw n c w (c.j/w) a else make n c w a).map (pack n.size)
    | none => if Step.judge n (Duo.read z+1) then some z else none
  else none

theorem sameWord (D n : ℕ) (z : Bits) : issueLog D n z=issue D n z := by
  unfold issueLog issue
  split
  · cases Order.select n with
    | none => rfl
    | some c =>
      dsimp only
      split
      next h => rw [draw_eq _ _ _ _ _ (Nat.div_mul_cancel h).symm]
      · rfl
  · rfl

theorem passes {D n : ℕ} {z y : Bits} (h : issueLog D n z=some y) :
    Order.accept D n y=true := by rw [sameWord] at h;exact Order.passes h

end BitRace.PlusTrace.Turn.History
