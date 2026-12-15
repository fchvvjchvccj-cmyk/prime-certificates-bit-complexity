import BitRace.EF.Criterion.Resident

/-! 每个模乘前的列整理。控制位为真表示乘常驻底数，为假表示平方。 -/

namespace BitRace.EF.Criterion.Mont

open Sweep MulDigit BitRace.Replay

def operand (op : Bool) (z B : ℕ) := if op then B else z

variable {K N y n z B : ℕ} {S : Type} {P : S → Cmd S}
  {e : Lane K ≃ Column (width K)} {d : Ext K} {u a b : Bits} {tree : Tree}

def setRule (e : Lane K ≃ Column (width K)) (d : Ext K)
    (op : Bool) : Rule Bool (wide K) := fun first c =>
  let (r,v) := d.symm c
  let (_,_,m,t,_) := e.symm r
  (false,d (e (t,if op then v else t,m,0,first),v))

theorem sheet_cons (e : Lane K ≃ Column (width K)) (d : Ext K) (N x y n z i B : ℕ) :
    sheet e d (N+1) x y n z i B =
      d (e (lane K x y n z i), digit K B) ::
      sheet e d N (x/2^K) (y/2^K) (n/2^K) (z/2^K) (i/2) (B/2^K) := rfl

theorem aligned (e : Lane K ≃ Column (width K)) (d : Ext K)
    (op first : Bool) (N y n z B : ℕ) :
    (walk (setRule e d op) first (sheet e d N 0 y n z 0 B)).2 =
      sheet e d N z (operand op z B) n 0 first.toNat B := by
  induction N generalizing y n z B first with
  | zero => rfl
  | succ N ih =>
    have he : setRule e d op first (d (e (lane K 0 y n z 0), digit K B)) =
        (false,d (e (lane K z (operand op z B) n 0 first.toNat), digit K B)) := by
      have h₀ : digit K 0 = 0 := Fin.ext (Nat.zero_mod _)
      cases op <;> cases first <;> simp [lane,setRule,operand,h₀]
    have hv : (operand op z B)/2^K = operand op (z/2^K) (B/2^K) := by cases op <;> rfl
    have hf : first.toNat / 2 = 0 := by cases first <;> rfl
    simp only [sheet_cons,walk,he,Nat.zero_div,ih,Bool.toNat_false,hv,hf]

abbrev Setup (K : ℕ) := PC Bool (wide K)

def launch (K : ℕ) : Setup K := .enter false true

theorem align {ι : Setup K → S} {exit : S} {op : Bool}
    (h : Connected P (act (setRule e d op)) ι) (next : ∀ q, ι (.done q) = exit)
    (r : Runs P exit u (stack (sheet e d N z (operand op z B) n 0 1 B) a) b tree) :
    Runs P (ι (launch K)) u (stack (sheet e d N 0 y n z 0 B) a) b
      (timed (cost (wide K) N) tree) := by
  rw [← congrArg (cost (wide K)) (sheet_length e d N 0 y n z 0 B)]
  unfold launch
  apply both_runs h
  simp only [next,both,walk_back,Sweep.flip_flip]
  change Runs P exit u
    (stack (walk (setRule e d op) true (sheet e d N 0 y n z 0 B)).2 a) b tree
  rw [aligned]
  exact r

end BitRace.EF.Criterion.Mont
