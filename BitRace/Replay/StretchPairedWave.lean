import BitRace.Replay.StretchPairedAtlas

/-!
A retiming primitive for the paired five-lane product. The first and
middle sweeps may watch their own OUTPUT columns with a family of finite
states; there is no second input head. Only after the sweep can a selector
choose a lane of that family. The closing sweep instead rewrites the
same output column at once. These identities compose the raw rows BEFORE
a cut, and are used on sweeps with every row live. They do not silently
remove the fee for a discarded row. The raw control bound is finite for
each fixed K but much larger than the old compressed numbering.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Wave

open Replay Gearbox Horner Fintype

variable {Q U I : Type} {m K J x n t : ℕ}

def watch (A : Trim.Rule Q m m) (H : I → Trim.Rule U m m) :
    Trim.Rule (Q × (I → U)) m m := fun v c =>
  let w := A v.1 c
  ((w.1,fun i => (H i (v.2 i) w.2.2).1),w.2)

def both (A : Trim.Rule Q m m) (B : Trim.Rule U m m) :
    Trim.Rule (Q × U) m m := fun v c =>
  let w := A v.1 c
  let b := B v.2 w.2.2
  ((w.1,b.1),b.2)

theorem watched (A : Trim.Rule Q m m) (H : I → Trim.Rule U m m)
    (q : Q) (r : I → U) (cs : List (Column m)) :
    let w := Trim.trans A q cs
    Trim.trans (watch A H) (q,r) cs =
      ((w.1,fun i => (Trim.trans (H i) (r i) (w.2.map Prod.snd)).1),w.2) := by
  induction cs generalizing q r with
  | nil => rfl
  | cons c cs ih =>
    dsimp only
    rw [Trim.trans,ih,Trim.trans]
    simp only [watch,List.map_cons,Trim.trans]

theorem paired (A : Trim.Rule Q m m) (B : Trim.Rule U m m)
    (q : Q) (r : U) (cs : List (Column m)) :
    let w := Trim.trans A q cs
    let b := Trim.trans B r (w.2.map Prod.snd)
    Trim.trans (both A B) (q,r) cs = ((w.1,b.1),b.2) := by
  induction cs generalizing q r with
  | nil => rfl
  | cons c cs ih =>
    dsimp only
    rw [Trim.trans,ih,Trim.trans]
    simp only [both,List.map_cons,Trim.trans]

theorem plain (ds : List (Column m)) :
    (ds.map (fun c => (true,c))).map Prod.snd=ds := by
  induction ds with
  | nil => rfl
  | cons c ds ih => rw [List.map_cons,List.map_cons,ih]

def look (e : Wire K) (a : Block K) (ds : List (Column (5*K+1))) :=
  (Trim.trans (Gearbox.rule e a none) (Gearbox.blank K) ds).1

def eye (e : Wire K) (A : Trim.Rule Q (5*K+1) (5*K+1)) (sel : I → Block K) :=
  watch A (fun i => Gearbox.rule e (sel i) none)

theorem sweep (e : Wire K) (A : Trim.Rule Q (5*K+1) (5*K+1))
    (sel : I → Block K) (q : Q) {cs ds : List (Column (5*K+1))}
    (h : (Trim.trans A q cs).2=ds.map (fun c => (true,c))) :
    Trim.trans (eye e A sel) (q,fun _ => Gearbox.blank K) cs =
      (((Trim.trans A q cs).1,fun i => look e (sel i) ds),ds.map (fun c => (true,c))) := by
  unfold eye look
  rw [watched,h,plain]

theorem closing (A : Trim.Rule Q m m) (B : Trim.Rule U m m)
    (q : Q) (r : U) {cs ds es : List (Column m)}
    (h : (Trim.trans A q cs).2=ds.map (fun c => (true,c)))
    (g : (Trim.trans B r ds).2=es.map (fun c => (true,c))) :
    (Trim.trans (both A B) (q,r) cs).2=es.map (fun c => (true,c)) := by
  simpa only [paired,h,plain] using g

def digit (v : Latch K) := Horner.pick v.taps v.rem

theorem now (e : Wire K) (a : Block K) (y z m : ℕ)
    (pos : 0<J) (small : x<n) (mid : t<n) (fit : n<(2^K)^J) :
    let v := look e a (Gearbox.rows e J x y z n t m)
    v.flag=Gearbox.last J m ∧ v.feed=Gearbox.top K J (2^K*z) ∧ (digit v).val=Horner.amount a x t/n := by
  have h := Gearbox.scan e a none (Gearbox.blank K) y z m (small.trans fit) fit (mid.trans fit)
  have r := h.2.2 pos
  rw [show (Gearbox.blank K).prev.val=0 from rfl,Nat.zero_add] at r
  refine ⟨r.2,r.1,?_⟩
  apply Horner.selected a small mid fit.le
  intro i
  have u := h.2.1 i
  rw [show (Gearbox.blank K).rem=0 from rfl,show (Gearbox.blank K).taps=Horner.initial K from rfl,
    Horner.launch a x t i fit] at u
  exact u

theorem writeBack (e : Wire K) (a : Block K) (d : Guess K)
    (y z m : ℕ) (small : x<n) (mid : t<n) (fit : n<(2^K)^J)
    (right : d.val=Horner.amount a x t/n) :
    (Trim.trans (Gearbox.rule e a (some d)) (Gearbox.blank K) (Gearbox.rows e J x y z n t m)).2 =
      (Gearbox.rows e J x y (2^K*z) n (Horner.amount a x t%n) (2*m)).map (fun c => (true,c)) := by
  have u := Gearbox.scan e a (some d) (Gearbox.blank K) y z m (small.trans fit) fit (mid.trans fit)
  apply u.1.trans
  rw [Gearbox.output]
  simp only [Gearbox.blank,Fin.val_zero,Bool.toNat_false,Nat.zero_add]
  rw [Horner.launch a x t d fit,Gearbox.reduce e J x y (2^K*z) n _ (2*m),
    Horner.remainder (by omega) right fit]

abbrev Open (K : ℕ) := Lathe.Ready K × (Block K → Latch K)
abbrev Move (K : ℕ) := Latch K × (Unit → Latch K)
abbrev Shut (K : ℕ) := Latch K × Lathe.Ready K
abbrev Site (K : ℕ) (Q : Type) := Trim.PC Q (5*K+1) (5*K+1)
abbrev Place (K : ℕ) := Site K (Open K) ⊕
  Block K × Guess K × ((Block K × Site K (Move K)) ⊕ Site K (Shut K))

def cells (B : ℕ) := (4*B)^(2*B)*B*B*2*B

def ceiling (B : ℕ) :=
  let L := cells B
  (2*B*L^B+B*(2*B)*(B*(L*L)+L*(2*B)))*(40*B^5)

theorem latches (K : ℕ) : card (Latch K)=cells (2^K) := by
  let e : Latch K ≃ Table K × Block K × Block K × Bool × Block K :=
    ⟨fun q => (q.taps,q.rem,q.prev,q.flag,q.feed),
      fun v => ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [card_congr e]
  simp only [card_prod,card_bool,Horner.size,Block,card_fin,cells]
  ring

theorem space (K : ℕ) : card (Place K) ≤ ceiling (2^K) := by
  have p := Atlas.pcs (Open K) K
  have q := Atlas.pcs (Move K) K
  have r := Atlas.pcs (Shut K) K
  have a : card (Open K)=2*2^K*cells (2^K)^(2^K) := by
    simp only [Open,Lathe.Ready,card_prod,card_fun,card_bool,Block,card_fin,latches]
    ring
  have b : card (Move K)=cells (2^K)*cells (2^K) := by
    simp only [Move,card_prod,card_fun,card_unit,pow_one,latches]
  have c : card (Shut K)=cells (2^K)*(2*2^K) := by
    simp only [Shut,Lathe.Ready,card_prod,card_bool,Block,card_fin,latches]
    ring
  rw [a] at p
  rw [b] at q
  rw [c] at r
  simp only [Place,Site,card_sum,card_prod,Block,Guess,card_fin]
  refine (Nat.add_le_add p (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.mul_le_mul_left _ q) r)))).trans_eq ?_
  unfold ceiling
  ring

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Wave
