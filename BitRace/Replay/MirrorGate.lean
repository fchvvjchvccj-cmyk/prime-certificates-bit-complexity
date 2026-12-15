import BitRace.Replay.MirrorMod

/-! 分流时顺便识别小表和模 30 的整除拒绝。小表只需知道长度是否达到四位。 -/

namespace BitRace.Replay.Mirror

open EF.Criterion.Sweep

abbrev Memory := Residue 120 × Fin 5
def size4 (k : ℕ) : Fin 5 := ⟨min 4 k,by omega⟩
def init : Memory := ((0,1),size4 0)
def feed (p : Memory) (d : Bool) := (step 120 p.1 d,size4 (p.2.val+1))

theorem summary (x : Bits) (p : Memory) :
    x.foldl feed p = (x.foldl (step 120) p.1, size4 (p.2.val+x.length)) := by
  induction x generalizing p with
  | nil =>
    refine Prod.ext rfl ?_
    apply Fin.ext
    simp [size4]
    omega
  | cons a xs ih =>
    rw [List.foldl_cons,ih,List.foldl_cons,List.length_cons]
    refine Prod.ext rfl ?_
    apply Fin.ext
    simp only [feed,size4]
    omega

def early (b r : ℕ) : Option Bool :=
  if b < 4 then some (decide (r=2 ∨ r=3 ∨ r=5 ∨ r=7))
  else if r%2=0 ∨ r%3=0 ∨ r%5=0 then some false else none

def verdict (n : ℕ) := early n.size n

theorem early_eq (n : ℕ) : early (size4 n.size).val (n%120) = verdict n := by
  simp only [verdict,early,size4,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 120),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 120),Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 120)]
  by_cases hs : n.size < 4
  · have small : n < 8 := Nat.size_le.mp (by omega : n.size ≤ 3)
    rw [ite_eq_left (by omega),ite_eq_left hs,Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right (by omega),ite_eq_right hs]

theorem early_sound {n : ℕ} {y : Bool} (h : verdict n = some y) : both n = y := by
  unfold verdict early at h
  split at h
  next h4 =>
    obtain rfl := Option.some.inj h
    rw [both,select,ite_eq_left h4]
  next h4 =>
    have large : 8 ≤ n := Nat.lt_size.mp (by omega : 3 < n.size)
    split at h
    next hf =>
      obtain rfl := Option.some.inj h
      have bad : ¬ n.Prime := by
        intro hp
        rcases hf with h|h|h
        · have := (Nat.dvd_prime hp).mp (by omega : 2 ∣ n)
          omega
        · have := (Nat.dvd_prime hp).mp (by omega : 3 ∣ n)
          omega
        · have := (Nat.dvd_prime hp).mp (by omega : 5 ∣ n)
          omega
      exact Bool.eq_false_iff.mpr (mt (both_iff n).mp bad)
    contradiction

variable {S : Type} {K : ℕ} [NeZero K] {M : S → Cmd S} {q : ℕ → Bool → S}
    {s : S} {t : Tree} {x a b : Bits}

def join (M : S → Cmd S) : Bool ⊕ S → Cmd (Bool ⊕ S)
  | .inl ok => .halt ok
  | .inr s => match M s with
    | .halt y => .halt y
    | .read j => .read fun d => .inr (j d)
    | .toss j => .toss fun d => .inr (j d)
    | .putA y z => .putA y (.inr z)
    | .putB y z => .putB y (.inr z)
    | .getA j => .getA fun d => .inr (j d)
    | .getB j => .getB fun d => .inr (j d)

theorem joined (h : Runs M s x a b t) : Runs (join M) (.inr s) x a b t := by
  induction h with
  | halt h => exact .halt (by rw [join,h])
  | read h _ ih => exact .read (by rw [join,h]) ih
  | toss h _ _ l r => exact .toss (by rw [join,h]) l r
  | putA h _ ih => exact .putA (by rw [join,h]) ih
  | putB h _ ih => exact .putB (by rw [join,h]) ih
  | getA h _ ih => exact .getA (by rw [join,h]) ih
  | getB h _ ih => exact .getB (by rw [join,h]) ih

def next (q : ℕ → Bool → S) (p : Memory) (wide : Bool) : Bool ⊕ S :=
  match early p.2.val p.1.1.val with
  | some ok => .inl ok
  | none => .inr (q p.1.1.val wide)

def kernel (K : ℕ) [NeZero K] (M : S → Cmd S) (q : ℕ → Bool → S) :=
  Monitor.watch feed (fun p => panel (K := K) (join M) (next q p))

def work (W : ℕ → ℕ) (n : ℕ) := if verdict n = none then W n else 0

open TwoTests

theorem execute (hk : 5 ≤ K) {n : ℕ} {W : ℕ → ℕ} (h : verdict n = none →
    Runs M (q (n%120) (long n.bits)) [] n.bits.reverse [] (ticks (W n) (both n))) :
    Runs (kernel K M q) (init,.inl .first) n.bits [] []
      (ticks (clock K n.bits + work W n) (both n)) := by
  rw [← PlusTrace.Route.Backend.before]
  apply with_control hk feed init (next q)
  simp only [next,summary,init,residue,Nat.size_eq_bits_len,zero_add,one_mul,ZMod.val_natCast,
    show (size4 0).val = 0 by rfl,early_eq,work]
  cases e : verdict n with
  | none =>
    rw [ite_eq_left rfl]
    exact joined (h e)
  | some y =>
    rw [ite_eq_right (by simp),early_sound e]
    exact .halt rfl

end BitRace.Replay.Mirror
