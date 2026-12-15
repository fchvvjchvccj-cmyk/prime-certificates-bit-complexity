import BitRace.Replay.NormThirdLayout

/-! 四个二进制计数交错存放，最低列在前。按列计时，尚不等同于 Runs 编译定理。 -/
namespace BitRace.NormOrbit.Third.Count

abbrev Lane := Fin 4
abbrev Row := Lane → Bool
abbrev Tape := List Row

def number (i : Lane) : Tape → ℕ
  | [] => 0
  | c::cs => (c i).toNat + 2*number i cs

def ones (i : Lane) : Tape → ℕ
  | [] => 0
  | c::cs => (c i).toNat + ones i cs

def mass (l : Tape) := ∑ i : Lane, ones i l

def toggle (c : Row) (i : Lane) : Row := fun j => if j=i then !(c j) else c j

def bump (i : Lane) : Tape → Tape
  | [] => [toggle (fun _ => false) i]
  | c::cs => toggle c i :: (if c i then bump i cs else cs)

def visits (i : Lane) : Tape → ℕ
  | [] => 1
  | c::cs => if c i then visits i cs + 1 else 1

theorem increment (i : Lane) (l : Tape) :
    number i (bump i l)=number i l+1 ∧
    ones i (bump i l)+visits i l=ones i l+2 ∧
    (bump i l).length≤l.length+1 := by
  induction l with
  | nil => simp [bump,number,toggle,ones,visits]
  | cons c cs ih =>
    cases e : c i <;>
      simp [bump,number,ones,visits,toggle,e] <;> omega

theorem other {i j : Lane} (ne : j≠i) (l : Tape) :
    number j (bump i l)=number j l ∧ ones j (bump i l)=ones j l := by
  induction l with
  | nil => simp [bump,number,toggle,ones,ne]
  | cons c cs ih =>
    cases e : c i <;> simp [bump,number,ones,toggle,e,ne,ih]

theorem amortized (i : Lane) (l : Tape) :
    mass (bump i l)+visits i l=mass l+2 := by
  have same : ∑ j ∈ Finset.univ.erase i, ones j (bump i l) =
      ∑ j ∈ Finset.univ.erase i, ones j l :=
    Finset.sum_congr rfl fun _ h => (other (Finset.mem_erase.mp h).1 l).2
  unfold mass
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => ones j l) (Finset.mem_univ i),same]
  have := (increment i l).2.1
  omega

def store : List Lane → Tape
  | [] => []
  | i::w => bump i (store w)

def passes : List Lane → ℕ
  | [] => 0
  | i::w => passes w + visits i (store w)

theorem sums (w : List Lane) :
    mass (store w)+passes w=2*w.length ∧ (store w).length≤w.length := by
  induction w with
  | nil => simp [mass,ones,store,passes]
  | cons i w ih =>
    have t := amortized i (store w)
    have len := (increment i (store w)).2.2
    rw [store,passes,List.length_cons];omega

theorem count (w : List Lane) (i : Lane) : number i (store w)=w.count i := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    by_cases e : i=j
    · subst j
      rw [store,(increment i _).1,ih,List.count_cons_self]
    rw [store,(other e _).1,ih,List.count_cons_of_ne (Ne.symm e)]

def Same (l : Tape) := ∀ c ∈ l, ∀ i, c i = c 0

theorem same_iff (l : Tape) : Same l ↔ ∀ i, number i l=number 0 l := by
  induction l with
  | nil => simp [Same,number]
  | cons c cs ih =>
    constructor
    · intro h i
      have tail : Same cs := fun d hd j => h d (List.mem_cons_of_mem _ hd) j
      rw [number,number,h c List.mem_cons_self i,ih.mp tail i]
    · intro h
      have both (i : Lane) : c i=c 0 ∧ number i cs=number 0 cs := by
        have e := h i
        rw [number,number] at e
        cases x : c i <;> cases y : c 0 <;> simp [x,y] at e ⊢ <;> omega
      intro d hd i
      rcases List.mem_cons.mp hd with rfl|m
      · exact (both i).1
      exact ih.mpr (fun j => (both j).2) d m i

theorem comparison (w : List Lane) :
    Same (store w) ↔ ∀ i, w.count i=w.count 0 := by
  simp only [same_iff,count]

/-- 输入每位读写各一步，结束两步。每次增量两步封底，旧列十八步，
新列省三次读取，最后每列清四步。 -/
def bill (b : ℕ) (w : List Lane) :=
  2*b+2+2*w.length+18*passes w+(store w).length

theorem price {b : ℕ} (w : List Lane) (spaced : 36*w.length≤b) :
    12*bill b w ≤ 37*b+24 := by
  obtain ⟨m,h⟩ := sums w
  unfold bill
  omega

def layout (w : List Lane) : Bits :=
  segment 163916809 false (36*w.count 0) ++ (segment 4278226894 true (36*w.count 1) ++
    (segment 656862 false (36*w.count 2) ++
      (segment 4294955542 true (36*w.count 3) ++ (80:ℕ).bits)))

theorem spaced {n : ℕ} {w : List Lane} (h : n.bits=layout w) :
    n.size=135+36*w.length := by
  have size : w.count 0+w.count 1+w.count 2+w.count 3=w.length := by
    clear h
    induction w with
    | nil => rfl
    | cons i l ih =>
      fin_cases i <;> simp at * <;> omega
  rw [← Nat.size_eq_bits_len,h,layout,List.length_append,List.length_append,
    List.length_append,List.length_append,(digit 163916809 _ _ (by decide)).1,
    (digit 4278226894 _ _ (by decide)).1,(digit 656862 _ _ (by decide)).1,
    (digit 4294955542 _ _ (by decide)).1,show (80:ℕ).bits.length=7 by decide]
  omega

theorem accepted {n : ℕ} {w : List Lane} (h : n.bits=layout w) (ok : Same (store w)) :
    n=value (w.count 0) ∧ 12*bill n.size w ≤ 37*n.size+24 := by
  have s := spaced h
  have e := (comparison _).mp ok
  refine ⟨(recognize _ _).mp ?_,price _ (by omega)⟩
  rw [h,layout,e 1,e 2,e 3,body]
  simp only [List.append_assoc]

end BitRace.NormOrbit.Third.Count
