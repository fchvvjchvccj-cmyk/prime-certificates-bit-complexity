import BitRace.Replay.ProbeHandoff
import BitRace.EF.DyadicPeriod

/-!
The ninth output rail on the paid two-pass frame.

The auxiliary modulus is 2^j-1. The high scan counts rows and remembers
the offset of the leading v bit, both saturated at five. Empty v selects
the highest physical row instead. The low scan rotates the actual seed
stream by five using a five-bit shift register. Widths three and four
wrap more than once; no width, distance, modulus or power is read from
the outside. The overlay preserves the partner's four X bits and final
control, not its fifth bit. Those X bits are not certified here.
-/
namespace BitRace.Replay.ProbeCold.Rotor

open Arithmetic
open Duplex (Stamp Extra Wide Machine High flag stamp summary tags marked middle
  finish exitReg extras wide bTape parseB projectB)
open PaidRows (cell)

abbrev Count := Fin 6
abbrev Meter := Count × Count
abbrev Belt := Fin 5 → Bool
abbrev State := Bool × Belt

def clip (r : ℕ) : Count := ⟨min 5 r,by omega⟩
def inc (r : Count) : Count := clip (r.val+1)

theorem clip_step (r : ℕ) : inc (clip r) = clip (r+1) := by
  apply Fin.ext
  change min 5 (min 5 r+1) = min 5 (r+1)
  omega

def pulse (seen : Bool) (z : Stamp) : Bool :=
  if seen then z.1.2.2.2 && z.2 else z.2

def measure (m : Meter) (z : Stamp) : Meter :=
  (inc m.1, if pulse true z then m.1 else m.2)

def target (j d : ℕ) := (j+4-d)%j

def belt (j d r : ℕ) : Belt :=
  fun i => decide ((r+i.val)%j = target j d)

def preload (m : Meter) : Belt :=
  if m.1.val=5 then fun i => decide (i.val+m.2.val=4)
  else belt m.1.val m.2.val 0

def slide (f : Belt) (bit : Bool) : Belt :=
  fun i => if lt : i.val+1<5 then f ⟨i.val+1,lt⟩ else bit

def patch (x : Extra) (b : Bool) : Extra :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,b)

def firstFour (z : Wide) : PaidRows.Cell × PaidRows.Cell :=
  (z.1,(z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1))
def ninth (z : Wide) := z.2.2.2.2.2

variable {S T : Type} (F : Machine S T)

def equip : Machine (S × Meter) (T × State) where
  seed := (F.seed,clip 0,clip 0)
  absorb s z := (F.absorb s.1 z,measure s.2 z)
  turn seen s := (F.turn seen s.1,seen.getD false,preload s.2)
  advance t z := (F.advance t.1 z,t.2.1,slide t.2.2 (pulse t.2.1 z))
  extra t z := patch (F.extra t.1 z) (t.2.2 0)

theorem preload_exact {j d : ℕ} (hd : d < j) :
    preload (clip j,clip d) = belt j d 0 := by
  by_cases long : 5 ≤ j
  · have h5 : (clip j).val=5 := Nat.min_eq_left long
    unfold preload
    simp only [h5,ite_true]
    funext i
    change decide (i.val+min 5 d=4) = decide ((0+i.val)%j=target j d)
    have hi := i.isLt
    rw [Nat.zero_add,Nat.mod_eq_of_lt (show i.val<j by omega),target]
    by_cases near : d ≤ 4
    · rw [show j+4-d=j+(4-d) by omega,Nat.add_mod_left,
        Nat.mod_eq_of_lt (show 4-d<j by omega)]
      exact decide_eq_decide.mpr (by omega)
    · rw [Nat.mod_eq_of_lt (show j+4-d<j by omega)]
      exact decide_eq_decide.mpr (by omega)
  · have j0 : (clip j).val=j := Nat.min_eq_right (by omega)
    have d0 : (clip d).val=d := Nat.min_eq_right (by omega)
    simp only [preload,j0,d0,ite_eq_right (show j≠5 by omega)]

/-- The vacated last slot is exactly the signal at the current row.
Adding two full periods works even when a five-place shift wraps twice. -/
theorem wrap_iff {j d r : ℕ} (hj : 3 ≤ j) (hd : d < j) (hr : r < j) :
    (r+5)%j = target j d ↔ r+d+1=j := by
  constructor
  · intro w
    unfold target at w
    have e := Nat.add_mod_eq_add_mod_right (2*j-5) w
    rw [show r+5+(2*j-5)=r+j+j by omega,
      show j+4-d+(2*j-5)=j-d-1+j+j by omega] at e
    simp only [Nat.add_mod_right] at e
    rw [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt (show j-d-1<j by omega)] at e
    omega
  · intro w
    rw [target,show r+5=j+4-d by omega]

theorem belt_step {j d r : ℕ} (hj : 3 ≤ j) (hd : d < j) (hr : r < j) :
    slide (belt j d r) (decide (r+d+1=j)) = belt j d (r+1) := by
  funext i
  unfold slide
  split
  · change decide ((r+(i.val+1))%j=target j d) =
      decide ((r+1+i.val)%j=target j d)
    rw [show r+(i.val+1)=r+1+i.val by omega]
  · have h := i.isLt
    change decide (r+d+1=j) = decide ((r+1+i.val)%j=target j d)
    rw [show r+1+i.val=r+5 by omega]
    exact decide_eq_decide.mpr (wrap_iff hj hd hr).symm

theorem full_turn (j d : ℕ) : belt j d j = belt j d 0 := by
  funext i
  simp only [belt,Nat.add_mod_left,Nat.zero_add]

def impulse : ℕ → ℕ → Bits
  | 0,_ => []
  | j+1,k => decide (k=1)::impulse j (k-1)

theorem no_impulse (j : ℕ) : val (impulse j 0) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change 2*val (impulse j 0)+0=0
    rw [ih]

theorem impulse_value {i j : ℕ} (h : i < j) : val (impulse j (i+1)) = 2^i := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    cases i with
    | zero =>
      change 2*val (impulse j 0)+1=1
      rw [no_impulse]
    | succ i =>
      have bit : decide (i+1+1=1) = false := decide_eq_false (by omega)
      rw [impulse,val,bit,Bool.toNat_false,Nat.add_zero,Nat.add_sub_cancel,
        ih (show i < j by omega),pow_succ,Nat.mul_comm]

def Ends : Bits → Prop
  | [] => True
  | b::bs => (bs=[] → b=true) ∧ Ends bs

theorem canonical_end (n : ℕ) : Ends n.bits := by
  induction n using Nat.binaryRec' with
  | zero => change True; trivial
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h,Ends]
    refine ⟨fun e => h ?_,ih⟩
    rewrite [← canon n,e]
    rfl

theorem remove_prefix (u w : Bits) (h : Ends (u++w)) : Ends w := by
  induction u with
  | nil => exact h
  | cons b u ih =>
    change ((u++w=[] → b=true) ∧ Ends (u++w)) at h
    exact ih h.2

theorem tail_end {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) : Ends x := by
  have h := canonical_end n
  rw [sh.encoded,word] at h
  exact remove_prefix _ _ (remove_prefix _ _ (remove_prefix _ _ h))

def lag (j : ℕ) (x : Bits) := if x.isEmpty then 0 else j-x.length

structure Profile (M : Machine S T) (c : Bool) (rs : List Tri) (x : Bits) : Prop where
  room : x.length ≤ rs.length
  found : (summary (equip M) c rs).1.getD false = (!x.isEmpty)
  width : (summary (equip M) c rs).2.2.1 = clip rs.length
  dist : (summary (equip M) c rs).2.2.2 = clip (lag rs.length x)
  signal : (tags (equip M) c rs).map (pulse true) = impulse rs.length x.length
  dry : x=[] → (tags (equip M) c rs).map (pulse false) = impulse rs.length rs.length

theorem is_first (c : Bool) (rs : List Tri) :
    (summary F c rs).1.isNone = rs.isEmpty := by
  cases rs <;> rfl

theorem profile {c : Bool} {rs : List Tri} {x : Bits}
    (fit : Fits c rs x) (last : Ends x) : Profile F c rs x := by
  induction fit with
  | done => exact ⟨Nat.le_refl 0,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  | @bit c r rs x _ ih =>
    rw [Ends] at last
    obtain ⟨high,tail⟩ := last
    obtain ⟨room,seen,width,dist,sigv,_⟩ := ih tail
    let q := summary (equip F) (debt c r) rs
    let z := stamp q (cell c r)
    change q.1.getD false = _ at seen
    change q.2.2.1 = _ at width
    change q.2.2.2 = _ at dist
    have first : q.1.isNone=rs.isEmpty := is_first _ _ _
    have lit : pulse true z = x.isEmpty := by
      change (upper c r && (q.1.isNone || (upper c r && !(q.1.getD false)))) = _
      rw [first,seen]
      cases x with
      | nil => rw [high rfl]; simp
      | cons a xs =>
        have notFirst : rs.isEmpty=false := by
          cases rs with
          | nil => simp at room
          | cons => rfl
        simp [notFirst]
    refine ⟨Nat.succ_le_succ room,?_,?_,?_,?_,by intro bad; cases bad⟩
    · change (q.1.getD false || upper c r) = true
      rw [seen]
      cases x with
      | nil => rewrite [high rfl]; rfl
      | cons => rfl
    · change inc q.2.2.1 = clip (rs.length+1)
      rw [width,clip_step]
    · change (if pulse true z then q.2.2.1 else q.2.2.2) =
        clip (rs.length+1-(x.length+1))
      rw [lit,width,dist,Nat.add_sub_add_right]
      cases x <;> rfl
    · change pulse true z :: (tags (equip F) (debt c r) rs).map (pulse true) =
        decide (x.length+1=1) :: impulse rs.length (x.length+1-1)
      rw [lit,sigv,Nat.add_sub_cancel]
      cases x with
      | nil => rfl
      | cons a xs => simp
  | @pad c r rs zero _ ih =>
    obtain ⟨_,seen,width,dist,sigv,dry⟩ := ih (by change True; trivial)
    let q := summary (equip F) (debt c r) rs
    let z := stamp q (cell c r)
    change q.1.getD false = _ at seen
    change q.2.2.1 = _ at width
    change q.2.2.2 = _ at dist
    have lit : pulse true z=false := by
      change (upper c r && _) = false
      rewrite [← zero]
      rfl
    have top : pulse false z=rs.isEmpty := by
      change (q.1.isNone || (upper c r && !(q.1.getD false))) = _
      rw [← zero,Bool.false_and,Bool.or_false]
      exact is_first _ _ _
    refine ⟨Nat.zero_le _,?_,?_,?_,?_,?_⟩
    · change (q.1.getD false || upper c r) = false
      rewrite [seen,← zero]
      rfl
    · change inc q.2.2.1 = clip (rs.length+1)
      rw [width,clip_step]
    · change (if pulse true z then q.2.2.1 else q.2.2.2) = clip 0
      rw [lit]
      exact dist
    · change pulse true z :: (tags (equip F) (debt c r) rs).map (pulse true) =
        false :: impulse rs.length 0
      rewrite [lit,sigv]
      rfl
    · intro _
      change pulse false z :: (tags (equip F) (debt c r) rs).map (pulse false) =
        decide (rs.length+1=1) :: impulse rs.length (rs.length+1-1)
      rw [top,dry rfl,Nat.add_sub_cancel]
      cases rs with
      | nil => rfl
      | cons a xs => simp

/-! The projection proof keeps the partner's old control and the
first eight emitted bits of every single output row. -/

theorem oldHigh (c : Bool) (rs : List Tri) :
    ((summary (equip F) c rs).1,(summary (equip F) c rs).2.1) = summary F c rs := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    rewrite [summary,summary,← ih]
    rfl

theorem oldTags (c : Bool) (rs : List Tri) : tags (equip F) c rs = tags F c rs := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    rewrite [tags,tags,ih,← oldHigh F (debt c r) rs]
    rfl

theorem oldMiddle (p : List Pair) : (middle (equip F) p).1 = middle F p := by
  unfold middle
  rewrite [← oldHigh F (fields p).2.debt (fields p).1]
  rfl

theorem oldLow (t : T × State) (zs : List Stamp) :
    (finish (equip F) t zs).1 = finish F t.1 zs ∧
    (extras (equip F) t zs).map firstFour = (extras F t.1 zs).map firstFour := by
  induction zs generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons z zs ih =>
    obtain ⟨a,b⟩ := ih ((equip F).advance t z)
    constructor
    · rewrite [finish,finish,a]
      rfl
    · rewrite [extras,extras,List.map_cons,List.map_cons,b]
      rfl

theorem preserve (p : List Pair) :
    (exitReg (equip F) p).1 = exitReg F p ∧
    (parseB (bTape (equip F) p)).map firstFour = (parseB (bTape F p)).map firstFour := by
  obtain ⟨a,b⟩ := oldLow F (middle (equip F) p) (marked (equip F) p)
  have w : marked (equip F) p = marked F p := oldTags F _ _
  rw [w,oldMiddle] at a b
  unfold exitReg bTape
  rw [w,Duplex.readB_exact,Duplex.readB_exact,List.map_reverse,List.map_reverse,b]
  exact ⟨a,rfl⟩

theorem spin_aux {j d : ℕ} (hj : 3 ≤ j) (hd : d < j) (seen : Bool)
    (t : T) (r : ℕ) (zs : List Stamp) (count : r+zs.length=j)
    (data : zs.map (pulse seen) = impulse zs.length (j-d-r)) :
    (finish (equip F) (t,seen,belt j d r) zs).2.2 = belt j d j ∧
    (extras (equip F) (t,seen,belt j d r) zs).map ninth =
      impulse zs.length (target j d+1-r) := by
  induction zs generalizing t r with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at count
    subst r
    exact ⟨rfl,rfl⟩
  | cons z zs ih =>
    rw [List.length_cons] at count
    have hr : r < j := by omega
    rw [List.length_cons,List.map_cons,impulse] at data
    obtain ⟨hdigit,htail⟩ := List.cons.inj data
    have leaf : pulse seen z = decide (r+d+1=j) := by
      rw [hdigit]
      exact decide_eq_decide.mpr (by omega)
    rw [Nat.sub_sub] at htail
    have run := ih (F.advance t z) (r+1) (by omega) htail
    have adv : (equip F).advance (t,seen,belt j d r) z =
        (F.advance t z,seen,belt j d (r+1)) := by
      change (F.advance t z,seen,slide (belt j d r) (pulse seen z)) = _
      rw [leaf,belt_step hj hd hr]
    have out : belt j d r 0 = decide (target j d+1-r=1) := by
      change decide ((r+0)%j=target j d) = _
      rw [Nat.add_zero,Nat.mod_eq_of_lt hr]
      exact decide_eq_decide.mpr (by omega)
    constructor
    · rw [finish,adv]
      exact run.1
    · rw [extras,adv,List.map_cons,run.2,List.length_cons,impulse]
      change belt j d r 0 :: _ = _
      rw [out,Nat.sub_sub]

theorem spin {j d : ℕ} (hj : 3 ≤ j) (hd : d < j) (seen : Bool)
    (t : T) (zs : List Stamp) (count : zs.length=j)
    (data : zs.map (pulse seen) = impulse j (j-d)) :
    (finish (equip F) (t,seen,belt j d 0) zs).2.2 = belt j d 0 ∧
    (extras (equip F) (t,seen,belt j d 0) zs).map ninth =
      impulse j (target j d+1) := by
  have a := spin_aux F hj hd seen t 0 zs (by omega) (by rw [count,Nat.sub_zero,data])
  rw [full_turn,count,Nat.sub_zero] at a
  exact a

theorem start_shape {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    lag p.length x < p.length ∧
    middle (equip F) p = (middle F p,!x.isEmpty,belt p.length (lag p.length x) 0) ∧
    (marked (equip F) p).map (pulse (!x.isEmpty)) =
      impulse p.length (p.length-lag p.length x) := by
  obtain ⟨room,seen,width,dist,active,dry⟩ := profile F sh.high (tail_end sh)
  have l : (fields p).1.length = p.length := rows_length _ _
  rw [l] at room width dist active dry
  have big := sh.big
  have lt : lag p.length x < p.length := by
    cases x with
    | nil => change 0 < p.length; omega
    | cons b bs => change p.length-(bs.length+1)<p.length; omega
  refine ⟨lt,?_,?_⟩
  · apply Prod.ext (oldMiddle F p)
    let q := summary (equip F) (fields p).2.debt (fields p).1
    change q.1.getD false = _ at seen
    change q.2.2.1 = _ at width
    change q.2.2.2 = _ at dist
    change (q.1.getD false,preload (q.2.2.1,q.2.2.2)) =
      (!x.isEmpty,belt p.length (lag p.length x) 0)
    rw [seen,width,dist,preload_exact lt]
  · cases x with
    | nil => exact dry rfl
    | cons b bs =>
      change (marked (equip F) p).map (pulse true) =
        impulse p.length (p.length-(p.length-(bs.length+1)))
      rw [show p.length-(p.length-(bs.length+1))=bs.length+1 by
        rw [List.length_cons] at room; omega]
      exact active

theorem fit_room {c : Bool} {rs : List Tri} {x : Bits} (fit : Fits c rs x) :
    x.length ≤ rs.length := by
  induction fit with
  | done => exact Nat.le_refl _
  | bit _ ih => exact Nat.succ_le_succ ih
  | pad => exact Nat.zero_le _

theorem position {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    target p.length (lag p.length x) = (n.size+4)%p.length := by
  have len : n.size = 3*p.length+x.length := by
    rw [← Nat.size_eq_bits_len,sh.encoded,word_length]
  have room := fit_room sh.high
  have l : (fields p).1.length = p.length := rows_length _ _
  rw [l] at room
  rw [len,show 3*p.length+x.length+4=x.length+4+3*p.length by omega,
    Nat.add_mul_mod_self_right,target]
  cases x with
  | nil =>
    change (p.length+4-0)%p.length=(0+4)%p.length
    rw [Nat.sub_zero,Nat.add_mod_left,Nat.zero_add]
  | cons b bs =>
    rw [List.length_cons] at room
    change (p.length+4-(p.length-(bs.length+1)))%p.length=(bs.length+1+4)%p.length
    rw [show p.length+4-(p.length-(bs.length+1))=bs.length+1+4 by omega]

def readWp (b : Bits) := (parseB b).reverse.map ninth

theorem wp_bits {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    (exitReg (equip F) p).2.2 = (middle (equip F) p).2.2 ∧
    readWp (bTape (equip F) p) = impulse p.length ((n.size+4)%p.length+1) := by
  obtain ⟨hd,init,pulseOk⟩ := start_shape F sh
  obtain ⟨closed,out⟩ := spin F sh.big hd (!x.isEmpty) (middle F p)
    (marked (equip F) p) (Duplex.marked_length _ _) pulseOk
  rw [position sh] at out
  rw [exitReg,readWp,bTape,Duplex.readB_exact,List.reverse_reverse,init]
  exact ⟨closed,out⟩

theorem wp_value {n : ℕ} {p : List Pair} {x : Bits} (sh : Shape n p x) :
    val (readWp (bTape (equip F) p)) = 2^(n.size+4) % (2^p.length-1) := by
  have big := sh.big
  rw [(wp_bits F sh).2,impulse_value (Nat.mod_lt _ (by omega))]
  have e := BitRace.EF.DyadicPeriod.all_ones (show 2≤p.length by omega) (n.size+4) 0
  rw [BitRace.EF.DyadicPeriod.squares,Nat.pow_zero,Nat.mul_one] at e
  exact e.symm

/-! A consumer may branch on all finite outputs. Its code receives the
original secondary tape and the actual nine-bit frame, not a decoded
integer. Off this subdomain the original local failure semantics apply. -/
theorem scheduled [Fintype S] [Fintype T] {k : ℕ} (K : Code k)
    (go : T × State → Fin (k+1)) :
    ∃ h : ℕ, ∃ P : Code h, ∀ n : ℕ,
      (∀ j Q, Domain n j Q → ∃ p x, Shape n p x ∧ p.length=j ∧
        dataQ (projectB (bTape (equip F) p))=Q ∧ (bTape (equip F) p).length=9*j ∧
        val (readWp (bTape (equip F) p)) = 2^(n.size+4) % (2^j-1) ∧
        (exitReg (equip F) p).2.2=(middle (equip F) p).2.2 ∧
        (exitReg (equip F) p).1=exitReg F p ∧
        (parseB (bTape (equip F) p)).map firstFour = (parseB (bTape F p)).map firstFour ∧
        ∀ (mode : Bool) (extra : Bits) (u : ℕ),
          run h P mode n extra u =
          evolve K mode (u-(n.size+45*j+8)) (go (exitReg (equip F) p))
            [] extra [] (bTape (equip F) p) []) ∧
      ((¬∃ j Q, Domain n j Q) → ∃ d, 1 ≤ d ∧ d ≤ 9*n.size+7 ∧
        ∀ (mode : Bool) (extra : Bits) (u : ℕ),
          run h P mode n extra u =
            if d ≤ u then (if mode && !extra.isEmpty then none else some (false,[]))
            else none) := by
  classical
  obtain ⟨h,P,main⟩ := Duplex.schedule (equip F) go K
  refine ⟨h,P,fun n => ⟨?_,(main n).2⟩⟩
  intro j Q dom
  obtain ⟨p,x,sh,hj,_,hq,_,len,ok⟩ := (main n).1 j Q dom
  refine ⟨p,x,sh,hj,hq,len,?_,(wp_bits F sh).1,(preserve F p).1,(preserve F p).2,ok⟩
  rw [wp_value F sh,hj]

end BitRace.Replay.ProbeCold.Rotor
