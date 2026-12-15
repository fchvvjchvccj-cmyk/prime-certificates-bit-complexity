import BitRace.Replay.StretchPairedHorner

/-!
A real pair of labelled sweeps on the private bit machine. This is a
physical Horner digit for ordinary residues, not a Montgomery product.
Use the five-block-plus-one geometry of EF18 (R0006), with the
third block the next shifted multiplier. The fourth is the modulus
and the fifth the canonical running remainder. A final one-bit marker
travels one position toward the most significant row. The first sweep
preserves the data and selects the quotient; the second rewrites in
place and prefetches the next digit. Both charge all row marks, even
for zero digits. The number K is fixed outside every run.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Gearbox

open Horner Replay

variable {K J x y z n t m : ℕ}

abbrev Lane (K : ℕ) := Block K × Block K × Block K × Block K × Block K × Bool
abbrev Wire (K : ℕ) := Lane K ≃ Column (5*K+1)

def mark (m : ℕ) := decide (m%2=1)

def col (K x y z n t m : ℕ) : Lane K :=
  (low K x,low K y,low K z,low K n,low K t,mark m)

def rows (e : Wire K) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (Column (5*K+1))
  | 0, _, _, _, _, _, _ => []
  | j+1, x, y, z, n, t, m => e (col K x y z n t m) ::
      rows e j (x/2^K) (y/2^K) (z/2^K) (n/2^K) (t/2^K) (m/2)

theorem count (e : Wire K) (J x y z n t m : ℕ) :
    (rows e J x y z n t m).length=J := by
  induction J generalizing x y z n t m with
  | zero => rfl
  | succ J ih => rw [rows,List.length_cons,ih]

theorem lowOffset (K v i J : ℕ) : low K (v+i*(2^K)^(J+1))=low K v := by
  apply Fin.ext
  rw [low,low,pow_succ,← Nat.mul_assoc]
  exact Nat.add_mul_mod_self_right _ _ _

theorem nextOffset (K v i J : ℕ) :
    (v+i*(2^K)^(J+1))/2^K=v/2^K+i*(2^K)^J := by
  rw [pow_succ,← Nat.mul_assoc,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]

theorem hidden (e : Wire K) (J x y z n t m i : ℕ) :
    rows e J x y z n (t+i*(2^K)^J) m = rows e J x y z n t m := by
  induction J generalizing x y z n t m with
  | zero => rfl
  | succ J ih =>
    rw [rows,rows,nextOffset,ih,col,col,lowOffset]

theorem reduce (e : Wire K) (J x y z n t m : ℕ) :
    rows e J x y z n t m=rows e J x y z n (t%(2^K)^J) m := by
  have h := hidden e J x y z n (t%(2^K)^J) m (t/(2^K)^J)
  rw [Nat.mul_comm (t/(2^K)^J),Nat.mod_add_div] at h
  exact h

theorem down {b a j : ℕ} (pos : 0<b) (fits : a < b^(j+1)) :
    a/b < b^j := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [← pow_succ])

def top (K J z : ℕ) := low K (z/(2^K)^(J-1))

def last (J m : ℕ) := mark (m/2^(J-1))

theorem upper (b : Block K) (J z : ℕ) :
    (b.val+2^K*z)/(2^K)^(J+1) = z/(2^K)^J := by
  rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt b.isLt,Nat.zero_add]

theorem hop (m : ℕ) (b : Bool) :
    mark (b.toNat+2*m)=b ∧ (b.toNat+2*m)/2=m := by
  cases b <;> simp [mark]
  omega

theorem splitBit (m : ℕ) : (mark m).toNat+2*(m/2)=m := by
  by_cases h : m%2=1 <;> simp [mark,h] <;> omega

structure Latch (K : ℕ) where
  taps : Table K
  rem : Block K
  prev : Block K
  flag : Bool
  feed : Block K

noncomputable section
deriving instance Fintype for Latch
end

def blank (K : ℕ) : Latch K := ⟨Horner.initial K,0,0,false,0⟩

def advance (a : Block K) (v : Latch K) (c : Lane K) : Latch K :=
  let (x,_,z,n,t,m) := c
  ⟨shift a x n v.rem v.taps,t,z,m,v.prev⟩

def draw (e : Wire K) (a : Block K) (d : Option (Guess K)) (v : Latch K)
    (c : Lane K) : Column (5*K+1) :=
  let (x,y,_,n,_,_) := c
  match d with
  | none => e c
  | some r => e (x,y,v.prev,n,low K (mass a x n v.rem v.taps r),v.flag)

def rule (e : Wire K) (a : Block K) (d : Option (Guess K)) :
    Trim.Rule (Latch K) (5*K+1) (5*K+1) :=
  fun v c => (advance a v (e.symm c),true,draw e a d v (e.symm c))

def output (e : Wire K) (a : Block K) (d : Option (Guess K)) (v : Latch K)
    (J x y z n t m : ℕ) :=
  match d with
  | none => rows e J x y z n t m
  | some r => rows e J x y (v.prev.val+2^K*z) n (total J a x n t v.rem v.taps r)
      (v.flag.toNat+2*m)

theorem lift (v : Block K) (x : ℕ) :
    low K (v.val+2^K*x)=v ∧ (v.val+2^K*x)/2^K=x := by
  refine ⟨Fin.ext ((Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt v.isLt)),?_⟩
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt v.isLt,Nat.zero_add]

theorem write (e : Wire K) (a : Block K) (d : Option (Guess K)) (v : Latch K)
    (x y z t m : ℕ) (fit : n<(2^K)^(J+1)) :
    output e a d v (J+1) x y z n t m =
      draw e a d v (col K x y z n t m) ::
      output e a d (advance a v (col K x y z n t m)) J
        (x/2^K) (y/2^K) (z/2^K) (n/2^K) (t/2^K) (m/2) := by
  cases d with
  | none => rfl
  | some r =>
    have h := parts a x t v.rem v.taps r fit
    rw [output,output,rows,h.2,(lift v.prev z).2,(hop m v.flag).2]
    have sc : (low K z).val+2^K*(z/2^K)=z := Nat.mod_add_div _ _
    simp only [advance,draw,col,(lift v.prev z).1,h.1,(hop m v.flag).1,sc,splitBit]

theorem signals (a : Block K) (v : Latch K) (x y z n t m : ℕ)
    (J : ℕ) (done : Latch K)
    (h : 0<J → done.feed = top K J ((low K z).val+2^K*(z/2^K)) ∧
      done.flag=last J (m/2))
    (base : J=0 → done=advance a v (col K x y z n t m)) :
    done.feed=top K (J+1) (v.prev.val+2^K*z) ∧ done.flag=last (J+1) m := by
  cases J with
  | zero =>
    rw [base rfl]
    change v.prev = low K ((v.prev.val+2^K*z)/(2^K)^0) ∧ mark m=mark (m/2^0)
    rw [pow_zero,pow_zero,Nat.div_one,Nat.div_one,(lift v.prev z).1]
    exact ⟨rfl,rfl⟩
  | succ J =>
    have sc : (low K z).val+2^K*(z/2^K)=z := Nat.mod_add_div _ _
    obtain ⟨u,w⟩ := h (Nat.succ_pos _)
    rw [sc] at u
    rw [u,w,top,top,last,last,Nat.add_sub_cancel,Nat.add_sub_cancel,
      upper,Nat.div_div_eq_div_mul,← pow_succ' 2]
    exact ⟨rfl,rfl⟩

theorem scan (e : Wire K) (a : Block K) (d : Option (Guess K)) (v : Latch K)
    (y z m : ℕ) (sx : x<(2^K)^J) (sn : n<(2^K)^J) (st : t<(2^K)^J) :
    let u := Trim.trans (rule e a d) v (rows e J x y z n t m)
    u.2 = (output e a d v J x y z n t m).map (fun c => (true,c)) ∧
    (∀ r, overflow u.1.taps u.1.rem r = total J a x n t v.rem v.taps r/(2^K)^J) ∧
    (0<J → u.1.feed=top K J (v.prev.val+2^K*z) ∧ u.1.flag=last J m) := by
  induction J generalizing x y z n t m v with
  | zero =>
    rw [Nat.lt_one_iff.mp sx,Nat.lt_one_iff.mp sn,Nat.lt_one_iff.mp st]
    refine ⟨by cases d <;> rfl,?_,by omega⟩
    intro r
    rw [shut,pow_zero,Nat.div_one]
    rfl
  | succ J ih =>
    let c := col K x y z n t m
    let w := advance a v c
    obtain ⟨shape,bills,flags⟩ := ih w (y/2^K) (z/2^K) (m/2)
      (down (Nat.two_pow_pos _) sx) (down (Nat.two_pow_pos _) sn) (down (Nat.two_pow_pos _) st)
    dsimp only
    rw [rows,Trim.trans,write e a d v x y z t m sn,List.map_cons]
    simp only [rule,Equiv.symm_apply_apply]
    refine ⟨congrArg (List.cons _) shape,?_,?_⟩
    · intro r
      have b := bills r
      have h := parts a x t v.rem v.taps r sn
      rw [pow_succ' (2^K) J,← Nat.div_div_eq_div_mul,h.2]
      exact b
    intro _
    apply signals a v x y z n t m J _ flags
    rintro rfl
    rfl

variable {S Q : Type} {C : S → Cmd S} {w p b : Bits} {tree : Tree}

theorem pass {f : Trim.PC Q (5*K+1) (5*K+1) → S} {go : Q → S}
    {A : Trim.Rule Q (5*K+1) (5*K+1)} (h : Trim.Linked C A f go)
    (v : Q) {cs ds : List (Column (5*K+1))} (pos : 0<J)
    (left : cs.length=J) (right : ds.length=J)
    (shape : (Trim.trans A v cs).2 = ds.map (fun c => (true,c)))
    (out : Runs C (go (Trim.trans A v cs).1) w (stack ds p) b tree) :
    Runs C (f (.entry v)) w (stack cs p) b (timed (ReadSigns.cost K J) tree) := by
  have complete : Trim.Cut (Trim.trans A v cs).2 ds := by
    rw [shape]
    refine ReadSigns.keep ds ?_
    intro bad
    rw [bad,List.length_nil] at right
    omega
  have ready := Trim.run h complete out
  rw [left,right] at ready
  have bill : ReadSigns.cost K J=Trim.price (5*K+1) (5*K+1) J J := by
    unfold ReadSigns.cost Trim.price
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_one]
    omega
  rw [bill]
  exact ready

abbrev PC (K : ℕ) := Trim.PC (Latch K) (5*K+1) (5*K+1)

def choose (g : Guess K → PC K → S) (v : Latch K) :=
  g (pick v.taps v.rem) (.entry (blank K))

def resume (go : Bool → Block K → S) (v : Latch K) := go v.flag v.feed

theorem twice {e : Wire K} (a : Block K)
    {f : PC K → S} {g : Guess K → PC K → S} {go : Bool → Block K → S}
    (first : Trim.Linked C (rule e a none) f (choose g))
    (second : ∀ r, Trim.Linked C (rule e a (some r)) (g r) (resume go))
    (pos : 0<J) (hx : x<n) (ht : t<n) (fit : n<(2^K)^J) (y z m : ℕ)
    (out : Runs C (go (last J m) (top K J (2^K*z))) w
      (stack (rows e J x y (2^K*z) n (amount a x t%n) (2*m)) p) b tree) :
    Runs C (f (.entry (blank K))) w (stack (rows e J x y z n t m) p) b
      (timed (2*ReadSigns.cost K J) tree) := by
  let cs := rows e J x y z n t m
  let v := (Trim.trans (rule e a none) (blank K) cs).1
  let r := pick v.taps v.rem
  have sx := hx.trans fit
  have st := ht.trans fit
  have check := scan e a none (blank K) y z m sx fit st
  have chosen : r.val=amount a x t/n := by
    apply selected a hx ht fit.le
    intro i
    have u := check.2.1 i
    rw [show (blank K).rem=0 from rfl,show (blank K).taps=Horner.initial K from rfl,
      Horner.launch a x t i fit] at u
    exact u
  let ds := rows e J x y (2^K*z) n (amount a x t%n) (2*m)
  have changeFrame := scan e a (some r) (blank K) y z m sx fit st
  have shape : output e a (some r) (blank K) J x y z n t m = ds := by
    rw [output]
    simp only [blank,Fin.val_zero,Bool.toNat_false,Nat.zero_add]
    rw [Horner.launch a x t r fit,reduce e J x y (2^K*z) n _ (2*m),
      remainder (by omega) chosen fit]
  have finish : Runs C (resume go (Trim.trans (rule e a (some r)) (blank K) cs).1)
      w (stack ds p) b tree := by
    obtain ⟨read,stop⟩ := changeFrame.2.2 pos
    unfold cs
    rw [resume,stop,read,show (blank K).prev.val=0 from rfl,Nat.zero_add]
    exact out
  have copy : (Trim.trans (rule e a (some r)) (blank K) cs).2 =
      ds.map (fun c => (true,c)) := by
    exact changeFrame.1.trans (congrArg (List.map (fun c => (true,c))) shape)
  have t2 := pass (second r) (blank K) pos (count e J x y z n t m)
    (show ds.length=J from count e _ _ _ _ _ _ _) copy finish
  rw [two_mul,timed_add]
  exact pass first (blank K) pos (count e J x y z n t m) (count e J x y z n t m) check.1 t2

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Gearbox
