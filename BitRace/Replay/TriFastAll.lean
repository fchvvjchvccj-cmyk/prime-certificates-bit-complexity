import BitRace.Replay.TriRun

/-! Full recovery, time and continuation in base 729. Adapted from the joint repository at R0010,
StrideClock, StrideInput and StrideGuard under tools/e3. -/
namespace BitRace.Replay.Composite.Ternary
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open Finset
variable {n p m b r s x h k g t j i : ℕ} {gs : List ℕ}
variable {xs : Rows} {w : Bits} {flag : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch


theorem scale (hl : 17 ≤ r) : 5625*(r+6) ≤ 2^r := by
  induction r,hl using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ];omega

def rounds (b : ℕ) := (b.size-1)/9+1

theorem large_samples :
    rounds 131072=2 ∧ bill 131072 1=2621429 ∧ bill 131072 2=4194285 ∧
    2*131072+bill 131072 2+3=4456432 := by decide

theorem measured (hn : Odd n) (big : 1 < n) :
    ∃ y j, (y = true ↔ detects n) ∧ 0 < j ∧ j ≤ rounds n.size ∧
      ∀ {S : Type} (go : Bool → S) (L : S → Cmd S) (u v : Bits) (tree : Tree),
        Runs L (go y) u n.bits.reverse v tree →
        Runs (wrap go L) (.inl .init) u n.bits.reverse v (timed (bill n.size j) tree) := by
  obtain ⟨gs,rfl⟩ := parse hn
  obtain ⟨eq,_,ls,ms⟩ := rows_eq gs
  have nz : seedRows gs ≠ [] := by
    cases gs with
    | nil => exact (big.ne rfl).elim
    | cons => simp [seedRows]
  have first : (raw gs).bits = true :: (raw gs).bits.tail := by rw [(binary gs).2];rfl
  have len : (raw gs).bits.tail.length+1 = (raw gs).size := by
    exact (congrArg List.length first.symm).trans (Nat.size_eq_bits_len _)
  let d := ((raw gs).size.size-1)/9
  have room (a : ℕ) (ha : a ∈ lens (seedRows gs)) : a < Rad^(d+1) := by
    rw [ls] at ha
    let row : Row := (List.replicate a true,true)
    have mem : row ∈ seedRows gs := List.mem_map.mpr ⟨a,ha,rfl⟩
    have sm : (data row).length ≤ (tape (seedRows gs)).length := by
      obtain ⟨l,r,e⟩ := List.append_of_mem mem
      rw [tape,e,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append]
      omega
    rw [eq] at sm
    simp [data,row,feed,Nat.size_eq_bits_len] at sm
    have hi : (raw gs).size < 2^((raw gs).size.size) := Nat.lt_size_self _
    apply (show a < (raw gs).size from by omega).trans
    have pad : 2^9 ≤ Rad := by decide
    apply hi.trans_le
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold d;omega : (raw gs).size.size ≤ 9*(d+1))).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_left pad _)
  obtain ⟨y,j,p,lo,hi,iff⟩ := path_exists d _ false nz room
  rw [ls,ms,exact_test] at iff
  refine ⟨y,j,iff,lo,hi,?_⟩
  intro S go L u v tr run
  have ready := wrapped go p (raw gs).bits.tail (u:=u) (v:=v) (tree:=tr) (L:=L) eq
  rw [len,← first] at ready
  exact ready run

structure Tail (S : Type) where
  P : S → Cmd S
  q : S
  tree : ℕ → Tree
  run : ∀ n : ℕ, Odd n → 1 < n → Runs P q [] n.bits.reverse [] (tree n)

def choose (s : S) : Bool → Unit ⊕ S
  | true => .inl ()
  | false => .inr s

def forward (P : S → Cmd S) : Unit ⊕ S → Cmd (Unit ⊕ S)
  | .inl _ => .halt false
  | .inr s => lift (P s)

theorem keep {s : S} (r : Runs L s u a v tree) : Runs (forward L) (.inr s) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [forward,h];rfl)
  | read h _ ih => exact .read (by rw [forward,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [forward,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [forward,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [forward,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [forward,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [forward,h];rfl) ih



end BitRace.Replay.Composite.Ternary


/-! The read loop counts the tail ones up to three and dispatches only the exact three-term case. Adapted from the joint repository at R0010,
StrideInput under tools/e3. -/
namespace BitRace.Replay.Composite.Ternary
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open Finset
variable {n p m b r s x h k g t j i : ℕ} {gs : List ℕ}
variable {xs : Rows} {w : Bits} {flag : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch


abbrev Count := Fin 4
def tagCount (d : ℕ) : Count := ⟨min d 3,by omega⟩
def second (c : Count) := decide (c.val=2)
def tally (d : ℕ) (w : Bits) := tagCount (d + w.count true)
def near (n : ℕ) := second (tally 0 n.bits.tail) = true

theorem add_bit (v : Bool) (w : Bits) (d : ℕ) :
    tally (tagCount (d+v.toNat)).val w = tally d (v::w) := by
  apply Fin.ext
  cases v <;> simp [tally,tagCount] <;> omega

theorem counted (h : detects n) : near n := by
  obtain ⟨g,rfl,_⟩ := h
  unfold near
  rw [(binary _).2]
  have nils (a : ℕ) : (List.replicate a false).count true=0 := by
    induction a with
    | zero => rfl
    | succ i ih => simp [List.replicate_succ,ih]
  simp [second,tally,tagCount,nils]

inductive Read where
  | one | head | next (c : Count) | save (x : Bool) (c : Count)
  deriving Fintype

def input (s : Count → S) (L : S → Cmd S) : (Read ⊕ Unit) ⊕ S → Cmd ((Read ⊕ Unit) ⊕ S)
  | .inl (.inl .one) => .putA true (.inl (.inl .head))
  | .inl (.inl .head) => .read (fun v => match v with
      | some x => .inl (.inl (.save x (tagCount x.toNat)))
      | none => .inl (.inr ()))
  | .inl (.inl (.next c)) => .read (fun v => match v with
      | some x => .inl (.inl (.save x (tagCount (c.val+x.toNat))))
      | none => .inr (s c))
  | .inl (.inl (.save x c)) => .putA x (.inl (.inl (.next c)))
  | .inl (.inr _) => .halt false
  | .inr q => lift (L q)

theorem loaded (s : Count → S) {q : S}
    (r : Runs L q u a v tree) : Runs (input s L) (.inr q) u a v tree := by
  induction r with
  | halt h => exact .halt (by rw [input,h];rfl)
  | read h _ ih => exact .read (by rw [input,h];rfl) ih
  | toss h _ _ ih jh => exact .toss (by rw [input,h];rfl) ih jh
  | putA h _ ih => exact .putA (by rw [input,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [input,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [input,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [input,h];rfl) ih

theorem reading (s : Count → S) (w : Bits) (c : Count)
    (r : Runs L (s (tally c.val w)) [] (w.reverse++a) v tree) :
    Runs (input s L) (.inl (.inl (.next c))) w a v (timed (2*w.length+1) tree) := by
  induction w generalizing a c with
  | nil =>
    have eq : tally c.val []=c := by apply Fin.ext;simp [tally,tagCount];omega
    rw [eq] at r
    rw [timed_succ]
    exact .read rfl (loaded s r)
  | cons x w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,← add_bit] at r
    rw [List.length_cons,show 2*(w.length+1)+1=2*w.length+1+1+1 by omega,
      timed_succ,timed_succ]
    exact .read rfl (.putA rfl (ih _ r))

theorem odd_input (s : Count → S) (hn : Odd n) (big : 1 < n)
    (r : Runs L (s (tally 0 n.bits.tail)) [] n.bits.reverse [] tree) :
    Runs (input s L) (.inl (.inl .one)) n.bits.tail [] [] (timed (2*n.size) tree) := by
  have original := OddPlan.odd_bits (Nat.odd_iff.mp hn)
  have head : n.bits = true :: n.bits.tail := by rw [original];rfl
  have high := Nat.lt_size.mpr (show 2^1 ≤ n by omega)
  have len := Nat.size_eq_bits_len n
  generalize hw : n.bits.tail = w at head r ⊢
  rw [head] at r len
  cases w with
  | nil => simp at len;omega
  | cons x w =>
    simp only [List.length_cons] at len
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      ← add_bit,zero_add] at r
    rw [show 2*n.size=2*w.length+1+1+1+1 by omega,timed_succ,timed_succ,timed_succ]
    exact .putA rfl (.read rfl (.putA rfl (reading _ _ _ r)))

def whereTo (s : S) (c : Count) : Board (Unit ⊕ S) :=
  if second c then .inl .init else .inr (.inr (.inr (.inr s)))

theorem bypass (q : S) (r : Runs L q u a v tree) :
    Runs (wrap (choose q) (forward L)) (.inr (.inr (.inr (.inr q)))) u a v tree := by
  apply Frame.swapped
  apply entering
  apply continue_loop
  apply leaving
  exact Frame.swapped (keep r)

abbrev Front (S : Type) := (Read ⊕ Unit) ⊕ Board (Unit ⊕ S)

def program (J : Tail S) : Front S → Cmd (Front S) :=
  input (whereTo J.q) (wrap (choose J.q) (forward J.P))

def label (b j : ℕ) := 2*b + if j=0 then 0 else bill b j
def outcome (J : Tail S) (n : ℕ) (y : Bool) := if y then Tree.halt false else J.tree n

theorem route (J : Tail S) (hn : Odd n) (big : 1 < n) :
    ∃ y j, (y = true ↔ detects n) ∧ (0 < j ↔ near n) ∧ j ≤ rounds n.size ∧
      Runs (program J) (.inl (.inl .one)) n.bits.tail [] []
        (timed (label n.size j) (outcome J n y)) := by
  by_cases h : near n
  · obtain ⟨y,j,eq,lo,hi,run⟩ := measured hn big
    refine ⟨y,j,eq,iff_of_true lo h,hi,?_⟩
    rw [label,ite_eq_right lo.ne',timed_add]
    apply odd_input _ hn big
    unfold near at h
    rw [whereTo,ite_eq_left h]
    apply run
    cases y with
    | true => exact .halt rfl
    | false => exact keep (J.run n hn big)
  · have no := mt counted h
    refine ⟨false,0,iff_of_false Bool.false_ne_true no,
      iff_of_false (by omega) h,Nat.zero_le _,?_⟩
    rw [label,ite_eq_left rfl,add_zero]
    apply odd_input _ hn big
    unfold near at h
    rw [whereTo,ite_eq_right h]
    exact bypass _ (J.run n hn big)

end BitRace.Replay.Composite.Ternary


/-! Reject detected triples before the tail and preserve all other answers. Adapted from the joint repository at R0010,
StrideGuard under tools/e3. -/
namespace BitRace.Replay.Composite.Ternary
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open Finset
variable {n p m b r s x h k g t j i : ℕ} {gs : List ℕ}
variable {xs : Rows} {w : Bits} {flag : Bool}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}
open BitRace.Frame.Watch

def Aligned (J : Tail S) (P : OddPlan (Front S)) :=
  P.K = program J ∧ (P.start = .inl (.inl .one) ∧ ∀ z, (P.tree 1).accept z = false) ∧
  ∀ n : ℕ, Odd n → 1 < n →
    ∃ y j, (y = true ↔ detects n) ∧ (0 < j ↔ near n) ∧ j ≤ rounds n.size ∧
      P.tree n = timed (label n.size j) (outcome J n y)

theorem install (J : Tail S) : ∃ P : OddPlan (Front S), Aligned J P := by
  have selectTree (n : ℕ) : ∃ T : Tree,
      (n%2=1 → Runs (program J) (.inl (.inl .one)) n.bits.tail [] [] T) ∧ (n=1 → ∀ z, T.accept z = false) ∧
      (Odd n → 1 < n → ∃ y j, (y = true ↔ detects n) ∧ (0 < j ↔ near n) ∧ j ≤ rounds n.size ∧
        T = timed (label n.size j) (outcome J n y)) := by
    by_cases ho : Odd n
    · by_cases big : 1 < n
      · obtain ⟨y,j,eq,pos,le,exec⟩ := route J ho big
        exact ⟨_,fun _ => exec,fun eq => (big.ne eq.symm).elim,fun _ _ => ⟨y,j,eq,pos,le,rfl⟩⟩
      · have : n=1 := by have := ho.pos;omega
        subst n
        exact ⟨.tick (.tick (.halt false)),fun _ => .putA rfl (.read rfl (.halt rfl)),
          fun _ _ => rfl,fun _ lt => (lt.ne rfl).elim⟩
    · exact ⟨.halt false,fun h => (ho (Nat.odd_iff.mpr h)).elim,fun _ _ => rfl,fun h => (ho h).elim⟩
  choose T spec using selectTree
  exact ⟨⟨program J,.inl (.inl .one),T,fun n => (spec n).1⟩,rfl,⟨rfl,(spec 1).2.1 rfl⟩,fun n => (spec n).2.2⟩

theorem finite_front [Fintype S] : Nonempty (Fintype (Front S ⊕ OddPlan.Extra)) :=
  ⟨inferInstance⟩

theorem accept_ticks (k : ℕ) (tree : Tree) (z : Bits) :
    (timed k tree).accept z = tree.accept z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [timed_succ,Tree.accept,ih]

variable {J : Tail S} {P : OddPlan (Front S)}

theorem pass (hP : Aligned J P) (hn : Odd n) (big : 1 < n) (miss : ¬ detects n) :
    ∃ j, (0 < j ↔ near n) ∧ j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.tree n).accept z = (J.tree n).accept z ∧
      (P.plan.tree n).time z = (J.tree n).time z + label n.size j + 1 := by
  obtain ⟨y,j,e,lo,hi,eq⟩ := hP.2.2 n hn big
  have no := Bool.eq_false_iff.mpr (mt e.mp miss)
  refine ⟨j,lo,hi,fun z => ?_⟩
  simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,no,outcome,
    Bool.false_eq_true,ite_false,Tree.accept,Tree.time,timed_time,accept_ticks,and_self]

theorem prime_word (hP : Aligned J P) (hp : n.Prime) (hn : Odd n) (z : Bits) :
    (P.plan.tree n).accept z = (J.tree n).accept z := by
  obtain ⟨_,_,_,a⟩ := pass hP hn hp.one_lt (fun h => safe h hp)
  exact (a z).1

theorem full_budget (hb : 131072 ≤ b) (le : j ≤ rounds b) :
    2048*(label b j+3) ≤ b^2 := by
  have size := Nat.lt_size.mpr (show 2^17 ≤ b by omega)
  have lo := Nat.lt_size.mp (by omega : b.size-1 < b.size)
  have bound := scale (by omega : 17 ≤ b.size-1)
  unfold rounds at le
  have high : 2048*(10+12*j) ≤ b := by omega
  have a : Sweep.cost 2 (b-1) ≤ 12*b := by unfold Sweep.cost;omega
  have cap : label b j+3 ≤ (10+12*j)*b := by
    unfold label bill
    have := Nat.mul_le_mul_left j a
    rw [add_mul,mul_comm 12 j,mul_assoc j]
    split <;> omega
  rw [sq]
  exact (Nat.mul_le_mul_left _ cap).trans (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ high)

theorem rejects (hP : Aligned J P) (hn : Odd n) (large : 131072 ≤ n.size) (hit : detects n) :
    ∃ j, 0 < j ∧ j ≤ rounds n.size ∧ ∀ z : Bits,
      (P.plan.tree n).accept z = false ∧ (P.plan.tree n).time z+1 = label n.size j+3 ∧
      2048*((P.plan.tree n).time z+1) ≤ n.size^2 ∧ (P.plan.tree n).time z+1 < CM.V n.size := by
  have gt := Nat.lt_size.mp (show 1 < n.size by omega)
  obtain ⟨y,j,e,lo,hi,eq⟩ := hP.2.2 n hn (by omega)
  have lim := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  have fee := full_budget large hi
  refine ⟨j,lo.mpr (counted hit),hi,fun z => ?_⟩
  simp only [OddPlan.plan,OddPlan.wrapped,Nat.odd_iff.mp hn,ite_true,eq,e.mpr hit,outcome,
    Tree.accept,Tree.time,timed_time,accept_ticks,Bool.false_and,true_and]
  omega

end BitRace.Replay.Composite.Ternary
