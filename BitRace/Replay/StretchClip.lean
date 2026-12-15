import BitRace.Replay.StretchStream

/-! Fixed finite storage, independent of J. Signed decoding is total;
clipping is proved inactive on every reachable record. -/
namespace BitRace.PowerClass.Stretch.Sparse.Descend

abbrev Tiny (r : ℕ) := Fin (2*r+1)
abbrev Pair (r : ℕ) := Tiny r × Tiny r
abbrev Note (K : ℕ) := Tiny ((2^K)^3) × Pair ((2^K)^3) × Pair ((2^K)^4)
abbrev Info (K : ℕ) := Pair (2^K) × Pair ((2^K)^4)

def store (r : ℕ) (x : ℤ) : Tiny r := ⟨(x+r).toNat%(2*r+1),Nat.mod_lt _ (by omega)⟩
def load {r : ℕ} (t : Tiny r) : ℤ := (t.val:ℤ)-r
def hold (r : ℕ) (x : Duo) : Pair r := (store r x.x,store r x.y)
def readPair {r : ℕ} (t : Pair r) : Duo := ⟨load t.1,load t.2⟩

def pack (K : ℕ) (s : Snapshot) : Note K :=
  (store _ s.w,hold _ s.roll,hold _ s.best)
def get {K : ℕ} (t : Note K) : Snapshot := ⟨load t.1,readPair t.2.1,readPair t.2.2⟩

theorem stored {r : ℕ} {x : ℤ} (h : |x|≤r) : load (store r x)=x := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  change (((x+(r:ℤ)).toNat%(2*r+1):ℕ):ℤ)-r=x
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem held {r : ℕ} {x : Duo} (h : height x≤r) : readPair (hold r x) = x := by
  obtain ⟨lo,hi⟩ := max_le_iff.mp h
  simp only [readPair,hold,stored lo,stored hi]

variable {K J : ℕ} {a : Duo} {r : ℤ} {m : Snapshot}

theorem safe (hk : 8≤K) (h : View K r a m) : get (pack K m) = m := by
  have hb : 4≤(2:ℤ)^K := (by decide : (4:ℤ)≤2^8).trans (pow_le_pow_right₀ (by decide) hk)
  obtain ⟨pos,hw⟩ := ww hb h.range
  have h1 : |m.w| ≤ (((2^K)^3 : ℕ):ℤ) := by rw [abs_of_pos pos];exact_mod_cast hw
  have h2 : height m.roll ≤ (((2^K)^3 : ℕ):ℤ) := by push_cast;exact roll_bound hk h
  have h3 : height m.best ≤ (((2^K)^4 : ℕ):ℤ) := by push_cast;exact h.size
  simp only [get,pack,stored h1,held h2,held h3]


def record (K : ℕ) (t : Note K) (a : Duo) :=
  pack K (addDigit (2^K) (get t) a)

theorem read_record (hk : 8≤K) {x : Duo} (h : View K r x m) (sz : padded (2^K) J a) :
    get ((digits (2^K) J a).foldl (record K) (pack K m)) =
      (digits (2^K) J a).foldl (addDigit (2^K)) m := by
  have hb : 4≤(2:ℤ)^K := (by decide : (4:ℤ)≤2^8).trans (pow_le_pow_right₀ (by decide) hk)
  induction J generalizing r a x m with
  | zero => exact safe hk h
  | succ j ih =>
    rw [digits,List.foldl_cons,List.foldl_cons,record,safe hk h]
    exact ih (clicked hk h (normed_low hb a)) (drop hb sz)

def hint (K : ℕ) (a : Duo) (s : Note K) : Info K :=
  (hold _ a,s.2.2)
def advice (K J : ℕ) (a : Duo) : Info K :=
  hint K (lowPair (2^K) a) ((digits (2^K) J a).foldl (record K) (pack K init))
def chooseMatrix (K : ℕ) (i : Info K) :=
  plan (readPair i.1) (readPair i.2) K

theorem truthful (hk : 8≤K) (sz : padded (2^K) J a) :
    chooseMatrix K (advice K J a) = matrix K J a := by
  have hb : 4≤(2:ℤ)^K := (by decide : (4:ℤ)≤2^8).trans (pow_le_pow_right₀ (by decide) hk)
  have hh : height (lowPair ((2:ℤ)^K) a) ≤ ((2^K:ℕ) : ℤ) := by
    push_cast
    have h := normed_low hb a
    unfold normed at h
    omega
  have t := congrArg Snapshot.best (read_record hk (empty K) sz)
  exact congrArg₂ (fun p q => plan p q K) (held hh) t

end BitRace.PowerClass.Stretch.Sparse.Descend
