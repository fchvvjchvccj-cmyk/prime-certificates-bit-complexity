import BitRace.LocalSlotRace

/-! An exact test for the remaining factor three. Adapted from the joint repository at R0010,
BlockShape, ShapePrime and ShapeDigit under tools/e3. -/
namespace BitRace.Replay.Composite.Ternary
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open Finset
variable {n p m b r s x h k g t j i : ℕ} {gs : List ℕ}

def rep (h r : ℕ) := ∑ i ∈ range r, ((2:ℕ)^h)^i

theorem one (_hh : 0 < h) (r : ℕ) :
    (2^h-1)*rep h r+1 = 2^(h*r) := by
  have eq := geom_sum_mul_add ((2:ℕ)^h-1) r
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity)),mul_comm] at eq
  rw [pow_mul]
  exact eq

theorem restriction (hh : 0 < h) (hr : 1 < r) (hp : (rep h r).Prime)
    (pr : p.Prime) (dv : p ∣ h*r) : p = r := by
  obtain ⟨d,hd⟩ := dv
  have pos := Nat.mul_pos hh (show 0 < r by omega)
  have pd : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ pos : 0 < p*d)
  have le : d ≤ h*(r-1) := by
    have lo := Nat.mul_le_mul_right d pr.two_le
    rw [← hd] at lo
    have hi := Nat.mul_le_mul_left h (show 2 ≤ r from hr)
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have high : 2^d ≤ rep h r := by
    apply (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) le).trans
    rw [pow_mul]
    exact single_le_sum (f:=fun i => ((2:ℕ)^h)^i) (fun i _ => Nat.zero_le _)
      (mem_range.mpr (by omega : r-1 < r))
  have divides := Nat.pow_sub_one_dvd_pow_sub_one 2
    (show d ∣ h*r from hd.symm ▸ dvd_mul_left _ _)
  rw [← one hh r,Nat.add_sub_cancel] at divides
  have gt := one_lt_pow₀ (by decide : 1 < (2:ℕ)) pd.ne'
  have cp := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2^d-1) (by omega))).symm
  have rem := Nat.mod_eq_zero_of_dvd (cp.dvd_of_dvd_mul_right divides)
  rw [Nat.pow_sub_one_mod_pow_sub_one] at rem
  have dh : d ∣ h := Nat.dvd_of_mod_eq_zero (by
    by_contra ne
    have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) ne
    omega)
  obtain ⟨k,hk⟩ := dh
  have eq : p=k*r := by
    apply Nat.eq_of_mul_eq_mul_left pd
    rw [mul_comm d p,← hd,hk,mul_assoc]
  have rd : r ∣ p := eq.symm ▸ dvd_mul_left _ _
  exact ((Nat.dvd_prime pr).mp rd).resolve_left (by omega) |>.symm

theorem necessary (hh : 0 < h) (hr : 1 < r) (hp : (rep h r).Prime) :
    r.Prime ∧ ∃ a : ℕ, h = r^a := by
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd hr.ne'
  have eq := restriction hh hr hp pr (dv.trans (dvd_mul_left r h))
  refine ⟨eq ▸ pr,_,Nat.eq_prime_pow_of_unique_prime_dvd hh.ne' ?_⟩
  exact fun a e => restriction hh hr hp a (e.trans (dvd_mul_right h r))

abbrev Rad := 729
def power (g : ℕ) := ∃ a : ℕ, g+1 = 3^a

theorem split (h : Rad ≤ g) : power g ↔ g%Rad = 728 ∧ power (g/Rad) := by
  unfold power Rad at *
  constructor
  · rintro ⟨a,e⟩
    have lo : 6 ≤ a := by
      by_contra! lt
      have := Nat.pow_lt_pow_right (by decide : 1 < (3:ℕ)) lt
      norm_num at this
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [pow_add] at e
    norm_num at e
    exact ⟨by omega,j,by omega⟩
  · rintro ⟨lo,j,e⟩
    refine ⟨6+j,?_⟩
    rw [pow_add]
    norm_num
    omega

abbrev Digit := Fin Rad
def smallPower (a : Digit) : Bool := decide (∃ j : Fin 7, a.val+1=3^j.val)

theorem short (h : g < Rad) : smallPower (⟨g,h⟩ : Digit)=true ↔ power g := by
  simp only [smallPower,decide_eq_true_eq]
  constructor
  · rintro ⟨a,e⟩;exact ⟨a.val,e⟩
  · rintro ⟨a,e⟩
    have le : a < 7 := by
      by_contra! ge
      have := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) ge
      unfold Rad at h
      norm_num at this
      omega
    exact ⟨⟨a,le⟩,e⟩

end BitRace.Replay.Composite.Ternary


/-! Two zero-runs in base 729. Adapted from the joint repository at R0010,
StrideCell, StrideWalk and StrideTest under tools/e3. -/
namespace BitRace.Replay.Composite.Ternary
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open Finset
variable {n p m b r s x h k g t j i : ℕ} {gs : List ℕ}

abbrev Counter := Digit × Bool
abbrev Row := Bits × Bool
abbrev Rows := List Row
variable {xs : Rows} {w : Bits} {flag : Bool}

def weigh (w : Bits) := w.count true
def tag (t : ℕ) : Counter := (⟨t%Rad,Nat.mod_lt _ (by decide)⟩,decide (Rad ≤ t))

def tick (s : Counter) (v : Bool) : Counter × Bool :=
  if v then
    let wrap := decide (s.1.val+1=Rad)
    ((⟨(s.1.val+1)%Rad,Nat.mod_lt _ (by decide)⟩,s.2 || wrap),wrap)
  else (s,false)

def add (t : ℕ) (v : Bool) := t + v.toNat

theorem tick_eq (t : ℕ) (v : Bool) :
    (tick (tag t) v).1 = tag (add t v) ∧
    t/Rad + (tick (tag t) v).2.toNat = add t v/Rad := by
  cases v with
  | false => simp [tick,add]
  | true =>
    simp only [tick,tag,add,Bool.toNat_true,ite_true,Prod.mk.injEq,Fin.mk.injEq,Rad]
    refine ⟨⟨by omega,Bool.eq_iff_iff.mpr ?_⟩,?_⟩
    · simp only [Bool.or_eq_true,decide_eq_true_eq]
      constructor
      · intro h
        apply decide_eq_true
        rcases h with h|h
        · omega
        · have := of_decide_eq_true h
          omega
      · intro h
        have := of_decide_eq_true h
        by_cases le : 729 ≤ t
        · exact .inl le
        · exact .inr (decide_eq_true (by omega))
    · by_cases e : t%729+1=729 <;> simp [e] <;> omega

def thin (t : ℕ) : Bits → Bits
  | [] => []
  | v::vs => (tick (tag t) v).2 :: thin (add t v) vs

theorem thin_size (w : Bits) (t : ℕ) :
    (thin t w).length = w.length ∧
    t/Rad + weigh (thin t w) = (t+weigh w)/Rad := by
  induction w generalizing t with
  | nil => simp [weigh,thin]
  | cons v vs ih =>
    have step := (tick_eq t v).2
    obtain ⟨l,h⟩ := ih (add t v)
    have wt (x : Bool) (w : Bits) : weigh (x::w) = x.toNat + weigh w := by
      cases x <;> simp [weigh,add_comm]
    rw [thin,List.length_cons,l,List.length_cons,wt,wt]
    rw [← Nat.add_assoc t v.toNat,← show add t v = t+v.toNat from rfl,← h]
    exact ⟨rfl,by omega⟩

def col (bit live : Bool) : Column 2 := ⟨[bit,live],rfl⟩
def data (a : Row) := a.1.map (col false) ++ [col true a.2]
def tape (xs : Rows) := xs.flatMap data
def marks (xs : Rows) := weigh (xs.map Prod.snd)
def lens (xs : Rows) := xs.map (fun row => weigh row.1)

def reduce (t : ℕ) : Rows → Rows
  | [] => []
  | (w,v)::ys => (thin 0 w,(tick (tag t) v).2)::reduce (add t v) ys

theorem reduce_info (xs : Rows) (t : ℕ) :
    (tape (reduce t xs)).length = (tape xs).length ∧
    (reduce t xs).map Prod.snd = thin t (xs.map Prod.snd) ∧
    lens (reduce t xs) = (lens xs).map (·/Rad) := by
  induction xs generalizing t with
  | nil => simp [reduce,tape,lens,thin]
  | cons row ys ih =>
    obtain ⟨w,v⟩ := row
    obtain ⟨a,b,c⟩ := ih (add t v)
    have s := thin_size w 0
    simp only [tape,List.flatMap_cons,reduce,data,List.length_append,List.length_map,
      List.length_cons,List.length_nil,lens,List.map_cons,thin] at a c ⊢
    simp only [Nat.zero_div,zero_add] at s
    rw [a,b,c,s.1,s.2]
    simp

theorem reduce_marks (xs : Rows) : marks (reduce 0 xs) = marks xs/Rad := by
  unfold marks
  rw [(reduce_info xs 0).2.1]
  simpa only [Nat.zero_div,zero_add] using (thin_size (xs.map Prod.snd) 0).2

structure Summary where
  ref : Option Digit
  ok : Bool
  more : Bool
  deriving Fintype

def fresh : Summary := ⟨none,true,false⟩
def record (q : Summary) (s : Counter) : Summary :=
  let a := q.ref.getD s.1
  ⟨some a,q.ok && decide (s.1.val=a.val),q.more || s.2⟩
def collect (q : Summary) (gs : List ℕ) :=
  gs.foldl (fun y a => record y (tag a)) q

abbrev Cursor := Summary × Counter × Counter

def start : Cursor := (fresh,tag 0,tag 0)
def pulse (q : Cursor) (b v : Bool) : Cursor × Column 2 :=
  if b then
    let a := tick q.2.2 v
    ((record q.1 q.2.1,tag 0,a.1),col true a.2)
  else
    let a := tick q.2.1 v
    ((q.1,a.1,q.2.2),col false a.2)

def action : Rule Cursor 2 :=
  fun q c => pulse q c.val.head! c.val[1]!

theorem block (q : Summary) (t g : ℕ) (w : Bits) (tail : List (Column 2)) :
    walk action (q,tag g,tag t) (w.map (col false) ++ tail) =
      let r := walk action (q,tag (g+weigh w),tag t) tail
      (r.1,(thin g w).map (col false) ++ r.2) := by
  induction w generalizing g with
  | nil => simp [weigh,thin]
  | cons v w ih =>
    have step : action (q,tag g,tag t) (col false v) =
        ((q,tag (add g v),tag t),col false (tick (tag g) v).2) := by
      rw [← (tick_eq g v).1];rfl
    have wt : g+weigh (v::w) = add g v+weigh w := by
      cases v <;> simp [weigh,add]; omega
    simp only [List.map_cons,List.cons_append,walk,step,thin,wt,ih]

theorem traverse (q : Summary) (t : ℕ) (xs : Rows) :
    walk action (q,tag 0,tag t) (tape xs) =
      ((collect q (lens xs),tag 0,tag (t+marks xs)),tape (reduce t xs)) := by
  induction xs generalizing q t with
  | nil => simp [walk,tape,collect,lens,marks,weigh,reduce]
  | cons row ys ih =>
    obtain ⟨w,v⟩ := row
    have wt : t+marks ((w,v)::ys) = add t v + marks ys := by
      cases v <;> simp [marks,weigh,add]; omega
    have step : action (q,tag (weigh w),tag t) (col true v) =
        ((record q (tag (weigh w)),tag 0,tag (add t v)),col true (tick (tag t) v).2) := by
      rw [← (tick_eq t v).1];rfl
    have unfoldTape (u : Bits) (b : Bool) (ys : Rows) :
        tape ((u,b)::ys) = u.map (col false) ++ col true b :: tape ys := by
      simp [tape,data]
    rw [wt,unfoldTape,block]
    simp only [zero_add,walk,step,ih,reduce,unfoldTape]
    rfl

theorem travel (xs : Rows) :
    both (act action) start (tape xs) =
      ((collect fresh (lens xs),tag 0,tag (marks xs)),tape (reduce 0 xs)) := by
  simp only [both,walk_back,Sweep.flip_flip]
  change walk action (fresh,tag 0,tag 0) (tape xs) = _
  rw [traverse,zero_add]

theorem fields (gs : List ℕ) (r : Digit) (ok more : Bool) :
    let q := collect ⟨some r,ok,more⟩ gs
    q.ref = some r ∧
    (q.ok = true ↔ ok = true ∧ ∀ a ∈ gs, a%Rad = r.val) ∧
    (q.more = true ↔ more = true ∨ ∃ a ∈ gs, Rad ≤ a) := by
  induction gs generalizing ok more with
  | nil => simp [collect]
  | cons a gs ih =>
    let q := record ⟨some r,ok,more⟩ (tag a)
    have h := ih q.ok q.more
    change (collect ⟨some r,q.ok,q.more⟩ gs).ref = _ ∧ _
    simp only [collect,List.foldl_cons,q,record,Option.getD_some,tag] at h ⊢
    rw [h.2.1,h.2.2]
    simp [h.1,and_assoc,or_assoc]
    exact fun _ _ => ⟨of_decide_eq_true,decide_eq_true⟩

theorem header (g : ℕ) (gs : List ℕ) :
    let q := collect fresh (g::gs)
    q.ref = some (tag g).1 ∧
    (q.ok = true ↔ ∀ a ∈ gs, a%Rad = g%Rad) ∧
    (q.more = true ↔ ∃ a ∈ g::gs, Rad ≤ a) := by
  have e : collect fresh (g::gs) = collect ⟨some (tag g).1,true,(tag g).2⟩ gs := by
    simp [collect,fresh,record]
  simp only [e]
  have p := fields gs (tag g).1 true (tag g).2
  rw [p.1,p.2.1,p.2.2]
  simp [tag]

end BitRace.Replay.Composite.Ternary
