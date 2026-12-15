import BitRace.Replay.TowerWrite

/-! 块数按读到的位计算。末块可为空，低块减去偏移量时须无借位。 -/
namespace BitRace.Tower.Load
open EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open BitRace.Frame (val buf buf_val val_lt val_append count)

variable {K : ℕ} {S : Type} {e : Lane K ≃ Column (width K)}
  {P : S → Cmd S} {i : State K → S} {exit : S} {x c d : ℕ}
  {u a b : Bits} {tree : Tree}

def cells (e : Lane K ≃ Column (width K)) (x c d : ℕ) (first : Bool) (l : Bits) (k : ℕ) :=
  rows e (2*count K l+k) (low first x) (low first (x+c))
    (val l-low first d) 0 (low first 1)

theorem leading (first : Bool) (fit : x+c<2^K) :
    low first x / 2^K = 0 ∧ low first (x+c) / 2^K = 0 ∧ low first 1 / 2 = 0 := by
  cases first
  · simp [low]
  · simp [low,Nat.div_eq_of_lt fit,Nat.div_eq_of_lt (show x<2^K by omega)]

theorem blankRows (e : Lane K ≃ Column (width K)) (k : ℕ) :
    rows e k 0 0 0 0 0 = List.replicate k (zero e) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rows,ih,List.replicate_succ,zero]

theorem tiny (e : Lane K ≃ Column (width K)) (first : Bool) (fit : x+c<2^K)
    (d k : ℕ) {l : Bits} (lt : l.length<K) :
    cells e x c d first l k =
      cell e x c d first l :: zero e :: List.replicate k (zero e) := by
  have hi := (val_lt l).trans_le (Nat.pow_le_pow_right (by decide : 0<2) lt.le)
  obtain ⟨f,g,m⟩ := leading first fit
  have ct : count K l=1 := by rw [count,Nat.div_eq_of_lt lt]
  rw [cells,ct,show 2*1+k=k+1+1 by omega,rows,f,g,m,Nat.zero_div,
    Nat.div_eq_of_lt (by omega : val l-low first d < 2^K),blankRows,List.replicate_succ]
  rfl

theorem chunk (e : Lane K ≃ Column (width K)) (first : Bool) (fit : x+c<2^K)
    (k : ℕ) {l t : Bits} (hk : 0<K) (hl : l.length=K)
    (ok : low first d ≤ val (l++t) % 2^K) :
    cells e x c d first (l++t) k =
      cell e x c d first l :: cells e x c d false t (k+1) := by
  have hi := val_lt l
  rw [hl] at hi
  rw [val_append,hl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi] at ok
  have split : val (l++t) - low first d = val l-low first d + 2^K*val t := by
    rw [val_append,hl];omega
  have digitEq : digit K (val (l++t)-low first d) = digit K (val l-low first d) := by
    rw [split]
    exact Fin.ext (Nat.add_mul_mod_self_left _ _ _)
  have dv : (val (l++t)-low first d)/2^K = val t := by
    rw [split,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (by omega : val l-low first d < 2^K),zero_add]
  obtain ⟨f,g,m⟩ := leading first fit
  rw [cells,Frame.count_step hk l t hl,show 2*(count K t+1)+k=2*count K t+(k+1)+1 by omega,
    rows,f,g,m,Nat.zero_div,dv]
  unfold lane
  rw [digitEq]
  rfl

end BitRace.Tower.Load
