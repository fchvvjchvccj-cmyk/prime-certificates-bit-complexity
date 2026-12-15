import tools.e3.ClockRun
namespace BitRace.Replay.Composite.Clock
open Columns Finset

variable {w : ℕ} {Q : Type}

/-- 先补一个低位，再按每块 16384 位装入，最高块可以为空。 -/
def chunks (enc : Bits → Row w) : Bits → Bits → List (Row w) → List (Row w)
  | v,[],xs => enc v :: xs
  | v,d::u,xs => if v.length+1=16384 then chunks enc [] u (enc (d::v)::xs)
                 else chunks enc (d::v) u xs

theorem count_chunks (enc : Bits → Row w) (v u : Bits) (xs : List (Row w))
    (hv : v.length < 16384) :
    (chunks enc v u xs).length = (v.length+u.length)/16384+1+xs.length := by
  induction u generalizing v xs with
  | nil => rw [chunks,List.length_cons,List.length_nil];omega
  | cons d u ih =>
    rw [chunks,List.length_cons]
    split
    · rw [ih _ _ (by simp),List.length_nil,List.length_cons];omega
    · rw [ih _ _ (by rw [List.length_cons];omega),List.length_cons];omega

def group (i : ℕ) : Digit := ⟨(18*pick i-1)%288,Nat.mod_lt _ (by decide)⟩
theorem group_eq (i : ℕ) (hi : i < 4096) : (group i).val+1=18*pick i := by
  have := range_pick i hi
  simp only [group,Nat.mod_eq_of_lt (by omega : 18*pick i-1<288)]
  omega

def draw (F : ℕ → Tree) : ℕ → ℕ → Tree
  | 0,i => F i
  | k+1,i => .fork (draw F k i) (draw F k (i+2^k))

def body (P : Core Q w) (xs : List (Row w)) (i : ℕ) :=
  clip (sweepTime w xs.length) (observe P (288*xs.length) P.initial xs) (pick i*(18*xs.length))

noncomputable section
inductive Place (Q : Type) (w : ℕ)
  | rd (v : Buf 16384)
  | wr (done : Bool) (v : Buf (w+1))
  | sel (k : Fin 13) (i : Fin 4096)
  | go (g : Digit) (s : Head Q w)
  deriving Fintype
end

def enter (P : Core Q w) (k i : ℕ) : Place Q w :=
  if k=0 then .go (group i) (start false (before P.initial (group i) 0))
  else .sel ⟨k%13,by omega⟩ ⟨i%4096,by omega⟩

def send (P : Core Q w) (done : Bool) (v : Bits) : Place Q w :=
  if hv : v ≠ [] ∧ v.length ≤ w+1 then .wr done ⟨v,hv.2⟩
  else if done then enter P 12 0 else .rd (blank _)

def put (P : Core Q w) (done : Bool) (x : Row w) :=
  send P done (tag true x).val.reverse

def readTo (P : Core Q w) (enc : Bits → Row w) (v : Buf 16384) : Option Bool → Place Q w
  | none => put P true (enc v.val)
  | some d => if h : v.val.length+1 < 16384 then .rd ⟨d::v.val,h.le⟩
              else put P false (enc (d::v.val))

def program (P : Core Q w) (enc : Bits → Row w) : Place Q w → Cmd (Place Q w)
  | .rd v => .read (readTo P enc v)
  | .wr done v => .putA (v.val.head?.getD false) (send P done v.val.tail)
  | .sel k i => .toss (fun b => enter P (k.val-1) (if b then i.val+2^(k.val-1) else i.val))
  | .go g s => Third.mapCmd (.go g) (motor P g s)

variable (P : Core Q w) (enc : Bits → Row w)
theorem choose (xs : List (Row w)) (pos : 0 < xs.length) (k i : ℕ)
    (hk : k ≤ 12) (hi : i+2^k ≤ 4096) :
    Runs (program P enc) (enter P k i) [] (pack (xs.map (tag true))) [] (draw (body P xs) k i) := by
  induction k generalizing i with
  | zero =>
    have he := group_eq i (by simp at hi; omega)
    have hh := (range_pick i (by simp at hi; omega)).2
    have a := launch P (group i) xs pos (288*xs.length)
      (Nat.mul_le_mul_right _ (by omega))
    rw [he,mul_comm 18,mul_assoc] at a
    rw [draw,enter,ite_eq_left rfl]
    exact Third.embed (Place.go (group i)) (fun _ => rfl) a
  | succ k ih =>
    have l : i < 4096 := by have := Nat.two_pow_pos (k+1);omega
    rw [draw,enter,ite_eq_right (Nat.succ_ne_zero _)]
    rw [pow_succ] at hi
    refine .toss (j:=fun b => enter P k (if b then i+2^k else i)) ?_
      (ih _ (by omega) (by simp;omega)) (ih _ (by omega) (by simp;omega))
    simp only [program,Nat.mod_eq_of_lt (show k+1<13 by omega),Nat.mod_eq_of_lt l,Nat.add_sub_cancel]

theorem write (done : Bool) (v u a : Bits) (hv : v.length ≤ w+1) {t : Tree}
    (r : Runs (program P enc) (send P done []) u (v.reverse++a) [] t) :
    Runs (program P enc) (send P done v) u a [] (pad v.length t) := by
  induction v generalizing a with
  | nil => simpa [pad] using r
  | cons d v ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at r
    rw [List.length_cons,send,dite_eq_left ⟨List.cons_ne_nil _ _,hv⟩,pad,Function.iterate_succ_apply']
    exact .putA rfl (ih _ (by simp at hv;omega) r)

def packed (xs : List (Row w)) := pack (xs.map (tag true))
theorem put_run (done : Bool) (x : Row w) (u : Bits) (xs : List (Row w)) {t : Tree}
    (r : Runs (program P enc) (if done then enter P 12 0 else .rd (blank _))
      u (packed (x::xs)) [] t) :
    Runs (program P enc) (put P done x) u (packed xs) [] (pad (w+1) t) := by
  have a := write P enc done (tag true x).val.reverse u (packed xs)
    (by simp [(tag true x).property]) (t:=t) (by
      rw [List.reverse_reverse,send,dite_eq_right (by simp)]
      exact r)
  rwa [List.length_reverse,(tag true x).property] at a

theorem load (v u : Bits) (xs : List (Row w)) (hv : v.length < 16384) :
    Runs (program P enc) (.rd ⟨v,hv.le⟩) u (packed xs) []
      (pad (u.length+1+(w+1)*((v.length+u.length)/16384+1))
        (draw (body P (chunks enc v u xs)) 12 0)) := by
  induction u generalizing v xs with
  | nil =>
    rw [chunks,List.length_nil,add_zero,Nat.div_eq_of_lt hv,zero_add,mul_one,
      add_comm 1,pad,Function.iterate_succ_apply']
    exact .read (j:=readTo P enc ⟨v,hv.le⟩) rfl
      (put_run P enc true (enc v) [] xs (choose P enc (enc v::xs) (by simp) 12 0 le_rfl (by decide)))
  | cons d u ih =>
    rw [List.length_cons,show ∀ z, u.length+1+1+z = u.length+1+z+1 from fun z => by omega,
      pad,Function.iterate_succ_apply']
    refine .read (j:=readTo P enc ⟨v,hv.le⟩) rfl ?_
    simp only [List.head?_cons,List.tail_cons,readTo,chunks]
    by_cases h : v.length+1=16384
    · rw [dite_eq_right (by omega : ¬v.length+1<16384),ite_eq_left h,
        show (v.length+(u.length+1))/16384+1=(0+u.length)/16384+1+1 by omega,
        mul_add,mul_one,← add_assoc,add_comm _ (w+1),Function.iterate_add_apply]
      exact put_run P enc false (enc (d::v)) u xs (ih [] _ (by simp))
    · rw [dite_eq_left (by omega : v.length+1<16384),ite_eq_right h,
        show v.length+(u.length+1)=(d::v).length+u.length by simp;omega]
      exact ih _ _ (by simp;omega)

end BitRace.Replay.Composite.Clock
