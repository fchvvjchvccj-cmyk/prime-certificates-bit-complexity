import tools.e3.StrideGap

/-! 原始二进制数的最低一位以外，每位对应一列。列中第二位表示尚在计数。 -/
namespace BitRace.Replay.Composite.Stride

open Early DeepHalf LiveReuse BitRace.Marked.MontGuard
open BitRace.Frame.Factor BitRace.Frame.Factor.Half BitRace.ShortOrder
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep
open DuoStop DuoStop.Growing
variable {M n p m b r s x c t h k : ℕ} {z : Bits}
abbrev Rad := 256
abbrev Digit := Fin Rad
abbrev Counter := Digit × Bool
abbrev Row := Bits × Bool
abbrev Rows := List Row
variable {g t j i : ℕ} {xs : Rows} {w : Bits} {flag : Bool}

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
        by_cases le : 256 ≤ t
        · exact .inl le
        · exact .inr (decide_eq_true (by omega))
    · by_cases e : t%256+1=256 <;> simp [e] <;> omega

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

end BitRace.Replay.Composite.Stride
