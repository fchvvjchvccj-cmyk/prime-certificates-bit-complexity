import BitRace.Replay.Composite.Loader

/-! 从奇数的尾串逐位提取 n−1 的最大二幂因子，同时写出原数和空白轨。 -/
namespace BitRace.Replay.Composite.Dyadic

open Radix Radix.Pre BitRace.Replay.Composite.Affine Columns
noncomputable section

def low : Bits → ℕ
  | [] => 0
  | true::_ => 1
  | false::xs => 2*low xs

def factor (n : ℕ) := 2*low (n/2).bits

theorem low_spec (n : ℕ) (h : 0 < n) :
    ∃ r u : ℕ, low n.bits = 2^r ∧ n = low n.bits * (2*u+1) := by
  induction n using Nat.binaryRec' with
  | zero => omega
  | bit d n hn ih =>
    rw [Nat.bits_append_bit n d hn]
    cases d
    · simp [Nat.bit] at h
      obtain ⟨r,u,hr,hu⟩ := ih (by omega)
      exact ⟨r+1,u,by rw [low,hr,pow_succ,mul_comm],by simp [Nat.bit,low,mul_assoc,← hu]⟩
    · exact ⟨0,n,rfl,by simp [Nat.bit,low]⟩

variable {n K : ℕ}

theorem spec (ho : n%2 = 1) (hn : 1 < n) :
    0 < factor n ∧ factor n < n ∧ (n-1)%factor n = 0 ∧
      ∃ r u : ℕ, factor n = 2^(r+1) ∧ n = factor n*(2*u+1)+1 := by
  obtain ⟨r,u,hr,hu⟩ := low_spec (n/2) (by omega)
  have hq : factor n = 2^(r+1) := by rw [factor,hr,pow_succ,mul_comm]
  have he : n = factor n*(2*u+1)+1 := by rw [factor,mul_assoc,← hu]; omega
  have hl := Nat.le_mul_of_pos_right (factor n) (by omega : 0 < 2*u+1)
  have hm : (n-1)%factor n = 0 := by
    rw [show n-1 = factor n*(2*u+1) by omega,Nat.mul_mod_right]
  exact ⟨by rw [hq]; positivity,by omega,hm,r,u,hq,he⟩

theorem packet_length (N n f u : ℕ) : (packet N n f u).length = 9*N := by
  have h (rs : List (Row (Fintype.card R))) : (pack rs).length = 9*rs.length := by
    induction rs with
    | nil => simp [pack]
    | cons r rs ih =>
      change (r.val ++ pack rs).length = _
      rw [List.length_append,ih,r.property.trans width,List.length_cons]
      omega
  rw [packet,h,rows_len]

def cell (d a : Bool) := (book R (fun
  | none => d
  | some .f => a
  | _ => false)).val

theorem cell_length (d a : Bool) : (cell d a).length = 9 :=
  (book R _).property.trans width

theorem split_packet (N n f : ℕ) (d a : Bool) :
    packet (N+1) (Nat.bit d n) (Nat.bit a f) 0 = cell d a ++ packet N n f 0 := by
  have h₁ : (fun t => bit (save (Nat.bit d n) (input (Nat.bit a f) 0) t)) =
      (fun t : R => match t with | none => d | some .f => a | _ => false) := by
    funext t
    rcases t with _|t
    · cases d <;> simp [save,bit,Nat.bit]
    cases t <;> cases a <;> simp [save,input,frame,bit,Nat.bit]
  have h₂ : (fun t => save (Nat.bit d n) (input (Nat.bit a f) 0) t / 2) =
      save n (input f 0) := by
    funext t
    rcases t with _|t
    · cases d <;> simp [save,Nat.bit]
      omega
    cases t <;> cases a <;> simp [save,input,frame,Nat.bit]
    omega
  rw [packet,rows,h₁,h₂]
  rfl

variable [NeZero K]

abbrev Q (K : ℕ) := Bool × Fin (2*K)

def state (K : ℕ) [NeZero K] (seen : Bool) (i : ℕ) : Q K :=
  (seen,⟨i%(2*K),Nat.mod_lt _ (by have := NeZero.pos K; omega)⟩)

def extra (K i : ℕ) := (2*K-i%(2*K))%(2*K)

theorem aligned (i : ℕ) (hi : 0 < i) : i+extra K i = height K i := by
  have hK : 0 < 2*K := by have := NeZero.pos K; omega
  have ⟨_,h₁,h₂⟩ := bounds hK hi
  have h₃ := Nat.div_add_mod i (2*K)
  have h₄ := Nat.mod_lt i hK
  unfold height extra
  by_cases h : i%(2*K) = 0
  · rw [h,Nat.sub_zero,Nat.mod_self,add_zero]
    apply le_antisymm h₁
    apply le_of_not_gt
    intro hlt
    have := Nat.le_of_lt_succ (show blocks (2*K) i < i/(2*K)+1 by
      apply Nat.lt_of_mul_lt_mul_left (a := 2*K)
      rw [Nat.mul_succ]
      omega)
    have := Nat.mul_le_mul_left (2*K) this
    omega
  · rw [Nat.mod_eq_of_lt (show 2*K-i%(2*K) < 2*K by omega)]
    have he : blocks (2*K) i = i/(2*K)+1 := by
      apply le_antisymm
      · apply Nat.le_of_lt_succ
        apply Nat.lt_of_mul_lt_mul_left (a := 2*K)
        rw [Nat.mul_succ,Nat.mul_succ]
        omega
      · apply Nat.lt_of_mul_lt_mul_left (a := 2*K)
        omega
    rw [he,Nat.mul_succ]
    omega

def w (K : ℕ) := 9*(2*K)

theorem wide (K : ℕ) [NeZero K] : 9 ≤ w K := by
  have := NeZero.pos K
  unfold w
  omega

def first (K : ℕ) [NeZero K] : Buf (w K) :=
  ⟨cell true false,by rw [cell_length]; exact wide K⟩

def rule (K : ℕ) [NeZero K] : Loader.Rule (Q K) (w K) where
  advance q d := state K (q.1 || d) (q.2.val+1)
  out q d := ⟨cell d (!q.1 && d),by rw [cell_length]; exact wide K⟩
  suffix q := ⟨packet (extra K q.2.val) 0 0 0,by
    rw [packet_length]
    exact Nat.mul_le_mul_left 9 (Nat.mod_lt _ (by have := NeZero.pos K; omega : 0 < 2*K)).le⟩
  reject q := !q.1

theorem next (i : ℕ) (s d : Bool) :
    (rule K).advance (state K s i) d = state K (s || d) (i+1) := by
  simp [rule,state,Nat.mod_add_mod]

theorem extract (n i : ℕ) (s : Bool) :
    Loader.data (rule K) (state K s i) n.bits =
      packet (n.bits.length+extra K (i+n.bits.length)) n (if s then 0 else low n.bits) 0 ∧
    (rule K).reject (n.bits.foldl (rule K).advance (state K s i)) =
      (!s && decide (n = 0)) := by
  induction n using Nat.binaryRec' generalizing i s with
  | zero => simp [Loader.data,rule,state,low,extra]
  | bit d n hn ih =>
    rw [Nat.bits_append_bit n d hn,Loader.data,List.foldl_cons,next,List.length_cons]
    obtain ⟨ht,hb⟩ := ih (i+1) (s || d)
    rw [ht,hb,show i+(n.bits.length+1)=i+1+n.bits.length by omega,Nat.succ_add n.bits.length]
    have hw : (if s then 0 else low (d::n.bits)) =
        Nat.bit (!s && d) (if s || d then 0 else low n.bits) := by
      cases s <;> cases d <;> simp [low,Nat.bit]
    rw [hw,split_packet]
    refine ⟨rfl,?_⟩
    cases s <;> cases d <;> simp [Nat.bit]

theorem loaded (ho : n%2 = 1) :
    (first K).val ++ Loader.data (rule K) (state K false 1) n.bits.tail =
      packet (height K n.size) n (factor n) 0 ∧
    (rule K).reject (n.bits.tail.foldl (rule K).advance (state K false 1)) = decide (n = 1) := by
  have hl := Nat.size_eq_bits_len n
  rw [OddPlan.odd_bits ho,List.length_cons] at hl
  rw [OddPlan.odd_bits ho,List.tail_cons]
  obtain ⟨ht,hb⟩ := extract (K := K) (n/2) 1 false
  rw [ht,hb]
  have he : n = Nat.bit true (n/2) := by simp [Nat.bit]; omega
  have hw : height K n.size = ((n/2).bits.length+extra K (1+(n/2).bits.length))+1 := by
    rw [← aligned n.size (by omega),show 1+(n/2).bits.length=n.size by omega]
    omega
  constructor
  · rw [hw]
    exact (split_packet _ (n/2) (low (n/2).bits) true false).symm.trans
      (by rw [← he]; rfl)
  · simp [show n/2 = 0 ↔ n = 1 by omega]

end
end BitRace.Replay.Composite.Dyadic
