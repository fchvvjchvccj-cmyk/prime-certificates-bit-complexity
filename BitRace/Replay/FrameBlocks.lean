import BitRace.Replay.FrameReader

/-! Block read laws. Tags distinguish the end of n from the following
raw random base. The first unread base bit is never probed. -/
namespace BitRace.Frame
open EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay

variable {K : ℕ} {S : Type} {e : Lane K ≃ Column (width K)} {d : Ext K}
    {P : S → Cmd S} {i : ReadPC K → S} {exit : S} {u a b : Bits} {tree : Tree}

theorem more_bit (h : Reader P e d i exit) (pre : Bits) (w : Bool)
    (hl : pre.length < K)
    (r : Runs P (i (takeBit e d pre w)) u a b tree) :
    Runs P (i (.flag (buf K pre))) u a (true::w::b) (timed 2 tree) := by
  refine .getB (h (.flag _)) ?_
  change Runs P (i (.read (buf K pre))) u a (w :: b) (Tree.tick tree)
  refine .getB (h (.read _)) ?_
  rw [buf_val hl.le]
  exact r

theorem full_block (h : Reader P e d i exit) (pre l : Bits) (hl : pre.length+l.length = K)
    (nz : l ≠ []) (r : Runs P (i (emit e d true (pre++l))) u a b tree) :
    Runs P (i (.flag (buf K pre))) u a (tagged l b) (timed (2*l.length) tree) := by
  induction l generalizing pre with
  | nil => contradiction
  | cons w l ih =>
    rw [List.length_cons] at hl
    rw [List.length_cons,tagged,show 2*(l.length+1) = 2+2*l.length by omega,timed_add]
    apply more_bit h pre w (by omega)
    have len : (pre++[w]).length = pre.length+1 := by simp
    rw [takeBit]
    rw [show pre++w::l = (pre++[w])++l by simp] at r
    by_cases empty : l = []
    · subst l
      simp only [List.length_nil] at hl
      rw [ite_eq_left (len.trans hl),List.length_nil,mul_zero]
      rw [List.append_nil] at r
      exact r
    · have := List.length_pos_iff.mpr empty
      rw [ite_eq_right (by omega : (pre++[w]).length ≠ K)]
      exact ih (pre++[w]) (by omega) empty r

theorem last_block (h : Reader P e d i exit) (pre l : Bits) (hl : pre.length+l.length < K)
    (r : Runs P (i (emit e d false (pre++l))) u a b tree) :
    Runs P (i (.flag (buf K pre))) u a (tape l b) (timed (2*l.length+1) tree) := by
  induction l generalizing pre with
  | nil =>
    rw [tape,List.length_nil,mul_zero,timed_succ]
    rw [List.length_nil,add_zero] at hl
    rw [List.append_nil] at r
    refine .getB (h (.flag _)) ?_
    change Runs P (i (emit e d false (buf K pre).val)) u a b tree
    rwa [buf_val hl.le]
  | cons w l ih =>
    rw [List.length_cons] at hl
    rw [List.length_cons,tape,show 2*(l.length+1)+1 = 2+(2*l.length+1) by omega,timed_add]
    apply more_bit h pre w (by omega)
    have len : (pre++[w]).length = pre.length+1 := by simp
    rw [takeBit]
    rw [ite_eq_right (by omega : (pre++[w]).length ≠ K)]
    exact ih (pre++[w]) (by omega) (by simpa using r)

theorem tape_prefix (x y b : Bits) : tape (x++y) b = tagged x (tape y b) := by
  induction x <;> simp [tagged,tape, *]

def zeros (e : Lane K ≃ Column (width K)) (d : Ext K) (l : Bits) :=
  sheet e d (count K l) 0 0 (val l) 0 0 0

theorem zeros_one (l : Bits) (hs : l.length < K) :
    zeros e d l = [blank e d (val l)] := by
  rw [zeros,count,Nat.div_eq_of_lt hs]
  rfl

theorem zeros_step (hk : 0 < K) (l rest : Bits) (hl : l.length = K) :
    zeros e d (l++rest) = blank e d (val l) :: zeros e d rest := by
  obtain ⟨first,last⟩ := parts l rest hl
  rw [zeros,count_step hk _ _ hl,sheet_cons,zeros]
  simp only [lane,blank,first,last,Nat.zero_div]

theorem flip_push (c : Column K) (l : List (Column K)) (a : Bits) :
    layout (flip (c::l)) ++ a = layout (flip l) ++ (true::(c.val.reverse++a)) := by
  simp [EF.Criterion.Sweep.flip,layout_append,layout,revCol]

def readCost (K : ℕ) (l : Bits) := 2*l.length + 1 + count K l * (wide K+1)

theorem pack (h : Reader P e d i exit) (hk : 0 < K) (l : Bits)
    (r : Runs P exit u (layout (flip (zeros e d l)) ++ a) b tree) :
    Runs P (i (readStart K)) u a (tape l b) (timed (readCost K l) tree) := by
  induction hl' : l.length using Nat.strong_induction_on generalizing l a with
  | ind k ih =>
    by_cases tiny : l.length < K
    · rw [zeros_one l tiny,flip_push] at r
      have wr := writer h false _ (blank e d (val l)).property.le r
      rw [(blank e d (val l)).property] at wr
      have done := last_block h [] l (by simpa using tiny) wr
      rw [readCost,count,Nat.div_eq_of_lt tiny,zero_add,one_mul,timed_add]
      exact done
    let front := l.take K
    let rest := l.drop K
    have hl : front.length = K := by simp [front, Nat.min_eq_left (le_of_not_gt tiny)]
    have eq : l = front++rest := (List.take_append_drop K l).symm
    have sub : rest.length < l.length := by simp [rest]; omega
    rw [eq,zeros_step hk _ _ hl,flip_push] at r
    have step := ih rest.length (by omega) rest r rfl
    have wr := writer h true _ (blank e d (val front)).property.le step
    rw [(blank e d (val front)).property] at wr
    have full := full_block h [] front (by simpa using hl)
      (List.ne_nil_of_length_pos (by omega)) wr
    have cost : readCost K (front++rest) = 2*front.length+(wide K+1+readCost K rest) := by
      rw [readCost,List.length_append,count_step hk _ _ hl,add_mul,one_mul,readCost]
      omega
    rw [eq,tape_prefix,cost,timed_add,timed_add]
    exact full

/-- Total time from high-first n on A to the reversed, padded sheet.
The raw base b stays untouched below the temporary tagged input. -/
def packCost (K n : ℕ) :=
  5*n.size + 8 + Marked.MontGuard.limbs n.size K * (wide K+1)

theorem pack_modulus (h : Reader P e d i exit) (hk : 0 < K) (n : ℕ)
    (r : Runs P exit u
      (stack (EF.Criterion.Sweep.flip (sheet e d (Marked.MontGuard.limbs n.size K) 0 0 n 0 0 0)) [])
      b tree) :
    Runs P (i .sep) u n.bits.reverse b (timed (packCost K n) tree) := by
  let z := n.bits ++ [false]
  have cnt : count K z = Marked.MontGuard.limbs n.size K := blocks hk n
  have value : val z = n := by rw [show z=n.bits++[false] from rfl,zero_last,decode_bits]
  have endrun : Runs P exit u (layout (flip (zeros e d z)) ++ [false]) b tree := by
    rw [zeros,cnt,value]
    exact r
  have hr := pack h hk z endrun
  rw [show tape z b = tagged n.bits (true :: false :: false :: b) from
    tape_prefix n.bits [false] b] at hr
  have atBottom : Runs P (i .bottom) u [] (tagged n.bits (true::false::false::b))
      (timed (readCost K z+1) tree) := by
    rw [timed_succ]
    exact .putA (h .bottom) hr
  have cp := copy h n.bits atBottom
  have len : z.length = n.size+1 := by simp [z,Nat.size_eq_bits_len]
  have bill : packCost K n = (3*n.bits.length+1 + (readCost K z+1))+1+1+1 := by
    rw [packCost,readCost,len,cnt,Nat.size_eq_bits_len]
    omega
  rw [bill,timed_succ,timed_succ,timed_succ,timed_add]
  exact .putB (h .sep) (.putB (h .pad) (.putB (h .tag) cp))

end BitRace.Frame
