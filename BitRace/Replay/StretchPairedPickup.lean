import BitRace.Replay.StretchPairedBinaryRun

/-!
One-hot selection from the actual modulus track. Each charged sweep
leaves the five data tracks intact and slides the selector once. The
high carry is the stopping signal. An extra sweep reinserts a low one.
The key is read from n itself; no second copy is assumed.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Pickup

open Replay Gearbox

variable {K J i d n : ℕ}

def field : ℕ → ℕ → Bits
  | 0,_ => []
  | j+1,x => mark x :: field j (x/2)

theorem length (j x : ℕ) : (field j x).length=j := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [field,List.length_cons,ih]

theorem offset (j x v : ℕ) : field j (x+v*2^j)=field j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [field,field,pow_succ,← Nat.mul_assoc,
      Nat.add_mul_div_right _ _ (by decide : 0<2),ih,mark,mark,Nat.add_mul_mod_self_right]

theorem projected (K x : ℕ) : field K (low K x).val = field K x := by
  have e := offset K (x%2^K) (x/2^K)
  rw [Nat.mul_comm (x/2^K),Nat.mod_add_div] at e
  exact e.symm

theorem join (a b x : ℕ) : field (a+b) x = field a x ++ field b (x/2^a) := by
  induction a generalizing x with
  | zero => rw [zero_add,field,List.nil_append,pow_zero,Nat.div_one]
  | succ a ih =>
    rw [Nat.succ_add,field,field,ih,List.cons_append,Nat.div_div_eq_div_mul,← pow_succ' 2 a]

theorem drop (x : ℕ) (le : d≤K) : (field K x).drop d=field (K-d) (x/2^d) := by
  have e := join d (K-d) x
  rw [Nat.add_sub_of_le le] at e
  rw [e]
  simpa only [length] using (List.drop_left (l₁:=field d x) (l₂:=field (K-d) (x/2^d)))

theorem folded (y : ZMod n) (j x : ℕ) (fit : x<2^j) :
    (field j x).reverse.foldl (BinaryRun.update y) 1=y^x := by
  induction j generalizing x with
  | zero =>
    have e : x=0 := Nat.lt_one_iff.mp fit
    subst x
    exact (pow_zero _).symm
  | succ j ih =>
    have small : x/2<2^j := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
      (by rw [← pow_succ]; exact fit)
    rw [field,List.reverse_cons,List.foldl_append,ih _ small,List.foldl_cons,List.foldl_nil]
    have v := splitBit x
    cases h : mark x with
    | false =>
      rw [h,Bool.toNat_false,Nat.zero_add] at v
      change y^(x/2)*y^(x/2)=y^x
      rw [← pow_add,← two_mul,v]
    | true =>
      rw [h,Bool.toNat_true] at v
      change y^(x/2)*y^(x/2)*y=y^x
      rw [← pow_add,← two_mul,← pow_succ,Nat.add_comm _ 1,v]

abbrev State (K : ℕ) := Bool × Block K
abbrev PC (K : ℕ) := Trim.PC (State K) (5*K+1) (5*K+1)

def rule (e : Wire K) : Trim.Rule (State K) (5*K+1) (5*K+1) :=
  fun q c =>
    let (x,y,z,v,t,b) := e.symm c
    ((b,if b then v else q.2),true,e (x,y,z,v,t,q.1))

def found (K : ℕ) : ℕ → ℕ → ℕ → Block K → Block K
  | 0,_,_,v => v
  | j+1,x,m,v => found K j (x/2^K) (m/2) (if mark m then low K x else v)

theorem dark (J x : ℕ) (v : Block K) : found K J x 0 v=v := by
  induction J generalizing x with
  | zero => rfl
  | succ j ih => exact ih _

theorem picked (v : Block K) (live : i<J) (x : ℕ) :
    found K J x (2^i) v=low K (x/(2^K)^i) := by
  induction J generalizing i x with
  | zero => omega
  | succ j ih =>
    cases i with
    | zero =>
      rw [found,pow_zero,pow_zero,Nat.div_one]
      exact dark _ _ _
    | succ i =>
      have bit : mark (2^(i+1))=false := by
        simp only [mark,pow_succ,Nat.mul_mod_left,zero_ne_one,decide_false]
      rw [found,bit,pow_succ 2,Nat.mul_div_cancel _ (by decide : 0<2)]
      change found K j (x/2^K) (2^i) v=_
      rw [ih (by omega),Nat.div_div_eq_div_mul,← pow_succ' (2^K)]

theorem trace (e : Wire K) (q : State K) (J x y z n t m : ℕ) :
    let r := Trim.trans (rule e) q (rows e J x y z n t m)
    r.2 = (rows e J x y z n t (q.1.toNat+2*m)).map (fun c => (true,c)) ∧
    r.1.2 = found K J n m q.2 ∧ (0<J → r.1.1=last J m) := by
  induction J generalizing q x y z n t m with
  | zero => exact ⟨rfl,rfl,by omega⟩
  | succ J ih =>
    let next : State K := (mark m,if mark m then low K n else q.2)
    obtain ⟨shape,read,stop⟩ := ih next (x/2^K) (y/2^K) (z/2^K) (n/2^K) (t/2^K) (m/2)
    have shift : next.1.toNat+2*(m/2)=m := splitBit m
    rw [shift] at shape
    dsimp only
    rw [rows,Trim.trans,rows,List.map_cons,(hop m q.1).2]
    have h : rule e q (e (col K x y z n t m)) =
        (next,true,e (col K x y z n t (q.1.toNat+2*m))) := by
      simp only [rule,Equiv.symm_apply_apply,next,col,(hop m q.1).1]
    rw [h]
    refine ⟨congrArg (List.cons _) shape,read,?_⟩
    intro _
    cases J with
    | zero =>
      rw [last,Nat.add_sub_cancel,pow_zero,Nat.div_one]
      rfl
    | succ J =>
      have a := stop (Nat.succ_pos _)
      rw [last,Nat.add_sub_cancel,Nat.div_div_eq_div_mul,← pow_succ' 2] at a
      exact a

theorem invisible (e : Wire K) (J x y z n t : ℕ) :
    rows e J x y z n t (2^J)=rows e J x y z n t 0 := by
  induction J generalizing x y z n t with
  | zero => rfl
  | succ J ih =>
    rw [rows,rows,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),ih,col,col,mark,
      Nat.mul_mod_left]
    rfl

theorem pass {S : Type} {C : S → Cmd S} {w p b : Bits} {tree : Tree}
    {e : Wire K} {f : PC K → S} {go : State K → S}
    (link : Trim.Linked C (rule e) f go) (pos : 0<J)
    (q : State K) (x y z n t m : ℕ)
    (out : Runs C (go (last J m,found K J n m q.2))
      w (stack (rows e J x y z n t (q.1.toNat+2*m)) p) b tree) :
    Runs C (f (.entry q)) w (stack (rows e J x y z n t m) p) b
      (timed (ReadSigns.cost K J) tree) := by
  obtain ⟨shape,sel,done⟩ := trace e q J x y z n t m
  refine Gearbox.pass link q pos (count e J x y z n t m)
    (count e J x y z n t (q.1.toNat+2*m)) shape ?_
  have eq : (Trim.trans (rule e) q (rows e J x y z n t m)).1 =
      (last J m,found K J n m q.2) := Prod.ext (done pos) sel
  rw [eq]
  exact out

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Pickup
