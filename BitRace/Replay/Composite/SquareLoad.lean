import BitRace.Replay.Composite.SquareChain

/-! 在原装载器的高端增加一个完整的双位块。固定系数乘法不会溢出。 -/
namespace BitRace.Replay.Composite.SquareTest

open Radix Radix.Pre BitRace.Replay.Composite.Dyadic Columns
noncomputable section

variable {A : Type} {n f h K b : ℕ}

theorem append_packet (hn : n < 2^h) (hf : f < 2^h) (k : ℕ) :
    packet h n f 0 ++ packet k 0 0 0 = packet (h+k) n f 0 := by
  induction h generalizing n f with
  | zero =>
    rw [show n = 0 by omega,show f = 0 by omega,zero_add]
    rfl
  | succ h ih =>
    rw [pow_succ] at hn hf
    obtain ⟨d,hd⟩ : ∃ d, n = Nat.bit d (n/2) := by
      by_cases h : n%2=0
      · exact ⟨false,by simp [Nat.bit]; omega⟩
      · exact ⟨true,by simp [Nat.bit]; omega⟩
    obtain ⟨e,he⟩ : ∃ e, f = Nat.bit e (f/2) := by
      by_cases h : f%2=0
      · exact ⟨false,by simp [Nat.bit]; omega⟩
      · exact ⟨true,by simp [Nat.bit]; omega⟩
    rw [hd,he,Nat.succ_add,split_packet,split_packet,List.append_assoc,
      ih (by omega) (by omega)]

def H (K b : ℕ) := height K b + 2*K
def rounds (K b : ℕ) := blocks (2*K) b + 1
def setup (K n : ℕ) := n.size + 27*H K n.size+1

theorem aligned (K b : ℕ) : ((base K)^2)^(rounds K b) = 2^(H K b) := by
  rw [rounds,pow_succ,height_eq,H,pow_add,base,← pow_mul,mul_comm K 2]

def FitsList (K : ℕ) (xs : List Test) := ∀ P ∈ xs, P.c+P.d^2 ≤ 2^(2*K)

theorem suite_fits (hK : 11 ≤ K) : FitsList K suite := by
  intro P hP
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 22 ≤ 2*K by omega))
  simp only [suite,List.mem_cons,List.not_mem_nil,or_false] at hP
  rcases hP with rfl|rfl|rfl|rfl <;> decide

theorem target_lt {P : Test} (hn : n < 2^h) (hc : P.c+P.d^2 ≤ 2^(2*K)) :
    target P n < 2^(h+2*K) := by
  have hp := P.pos
  rw [pow_add,mul_comm]
  unfold target
  nlinarith [Nat.mul_le_mul_right (2^h) hc,Nat.mul_lt_mul_of_pos_left hn hp,
    Nat.mul_le_mul_left (P.d^2) (show 1 ≤ 2^h by exact Nat.one_le_pow _ _ (by decide))]

def ext (F : Loader.Rule A (w K)) : Loader.Rule A (w K+w K) where
  advance := F.advance
  out q d := ⟨(F.out q d).val,(F.out q d).property.trans (Nat.le_add_right _ _)⟩
  suffix q := ⟨(F.suffix q).val ++ packet (2*K) 0 0 0,by
    rw [List.length_append,packet_length]
    exact Nat.add_le_add (F.suffix q).property le_rfl⟩
  reject := F.reject

theorem extension (F : Loader.Rule A (w K)) (q : A) (x : Bits) :
    Loader.data (ext F) q x = Loader.data F q x ++ packet (2*K) 0 0 0 := by
  induction x generalizing q with
  | nil => rfl
  | cons d x ih => rw [Loader.data,Loader.data,ih,List.append_assoc]; rfl

def lead (K : ℕ) [NeZero K] : Buf (w K+w K) :=
  ⟨(first K).val,(first K).property.trans (Nat.le_add_right _ _)⟩

theorem fit (hn : 0 < n) (hK : 0 < K) : n < 2^height K n.size := by
  have hb : 0 < n.size := Nat.lt_size.mpr (by rw [pow_zero]; exact hn)
  exact (Nat.lt_size_self n).trans_le
    (Nat.pow_le_pow_right (by decide) (bounds (by omega : 0 < 2*K) hb).2.1)

theorem load [NeZero K] (W : Screen.Filter A) (ho : n%2 = 1) :
    let F := ext (screen K W)
    let q := (Dyadic.state K false 1,W.start)
    (lead K).val ++ Loader.data F q n.bits.tail = packet (H K n.size) n (factor n) 0 ∧
    F.reject (n.bits.tail.foldl F.advance q) = blocked W n := by
  obtain ⟨he,hr⟩ := loaded (K := K) ho
  obtain ⟨hd,hs⟩ := combine W (Dyadic.state K false 1) W.start n.bits.tail
  have hn := fit (by omega : 0 < n) (NeZero.pos K)
  have hf : factor n < 2^height K n.size := by
    by_cases h : n=1
    · subst n; exact pow_pos (by decide) _
    · exact (Dyadic.spec ho (by omega)).2.1.trans hn
  constructor
  · rw [extension,hd,← List.append_assoc]
    exact (congrArg (· ++ packet (2*K) 0 0 0) he).trans (append_packet hn hf _)
  · change (screen K W).reject
      (n.bits.tail.foldl (screen K W).advance (Dyadic.state K false 1,W.start)) = _
    rw [hs]
    simp [screen,hr,blocked,Screen.Filter.blocks]

end
end BitRace.Replay.Composite.SquareTest
