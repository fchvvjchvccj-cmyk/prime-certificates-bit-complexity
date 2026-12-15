import RaceRouteReplay

/-! 连续除二时只弹出低位的零。读到第一个 1 就压回去，
    让同一个后继继续处理剩余奇部。分母模 8 的信息由入口提供。 -/

namespace BitRace.PlusTrace.Strip

open Replay EF.Criterion.Sweep

def minus (b : ℕ) : Bool := decide (b%8=3 ∨ b%8=5)

def sign (f : Bool) : ℤ := if f then -1 else 1

def walk (flip start : Bool) : ℕ → Bool
  | 0 => start
  | m+1 => walk flip (start ^^ flip) m

theorem jacobi (b z m : ℕ) (hb : Odd b) (d : Bool) :
    sign (walk (minus b) d m) * jacobiSym z b =
      sign d * jacobiSym ((2^m*z : ℕ) : ℤ) b := by
  induction m generalizing d with
  | zero => simp [walk]
  | succ m ih =>
    rw [walk,ih,pow_succ',mul_assoc,Nat.cast_mul 2,Nat.cast_ofNat,jacobiSym.mul_left]
    have h₂ : jacobiSym 2 b = sign (minus b) := by
      have hh := jacobiSym.even_odd (a := 2) (by decide) (Nat.odd_iff.mp hb)
      rw [show (2:ℤ)/2=1 by decide,jacobiSym.one_left] at hh
      simpa [minus,sign] using hh.symm
    rw [h₂]
    cases d <;> cases minus b <;> simp [sign]

inductive PC where
  | read (flip d : Bool)
  | restore (d : Bool)
  deriving Fintype

variable {S : Type} {M : S → Cmd S} {q : Bool → S}

def table (M : S → Cmd S) (q : Bool → S) : PC ⊕ S → Cmd (PC ⊕ S)
  | .inr s => match M s with
    | .halt b => .halt b
    | .read j => .read (fun v => .inr (j v))
    | .toss j => .toss (fun v => .inr (j v))
    | .putA v p => .putA v (.inr p)
    | .getA j => .getA (fun v => .inr (j v))
    | .putB v p => .putB v (.inr p)
    | .getB j => .getB (fun v => .inr (j v))
  | .inl (.read f d) => .getA (fun
    | some false => .inl (.read f (d ^^ f))
    | some true => .inl (.restore d)
    | none => .inr (q d))
  | .inl (.restore d) => .putA true (.inr (q d))

theorem embed {s : S} {x a b : Bits} {t : Tree} (h : Runs M s x a b t) :
    Runs (table M q) (.inr s) x a b t := by
  induction h with
  | halt h => exact .halt (by rw [table,h])
  | read h _ ih => exact .read (by rw [table,h]) ih
  | toss h _ _ l r => exact .toss (by rw [table,h]) l r
  | putA h _ ih => exact .putA (by rw [table,h]) ih
  | putB h _ ih => exact .putB (by rw [table,h]) ih
  | getA h _ ih => exact .getA (by rw [table,h]) ih
  | getB h _ ih => exact .getB (by rw [table,h]) ih

theorem run {z m : ℕ} (hz : Odd z) {x a b : Bits} {t : Tree} {f d : Bool}
    (h : Runs M (q (walk f d m)) x (z.bits ++ a) b t) :
    Runs (table M q) (.inl (.read f d)) x ((2^m*z).bits ++ a) b (timed (m+2) t) := by
  induction m generalizing d with
  | zero =>
    obtain ⟨k,hk⟩ := hz
    have he : z.bits = true :: k.bits := by rw [show z = Nat.bit true k by
      rw [Nat.bit_val];simpa using hk,Nat.bits_append_bit _ _ (by simp)]
    rw [he,List.cons_append] at h
    rw [pow_zero,one_mul,he,List.cons_append]
    exact .getA rfl (.putA rfl (embed h))
  | succ m ih =>
    have hp : 0 < z := by obtain ⟨k,hk⟩ := hz;omega
    have he : 2^(m+1)*z = Nat.bit false (2^m*z) := by
      rw [Nat.bit_val,pow_succ',mul_assoc];simp
    rw [he,Nat.bits_append_bit _ _ (by intro h₀;exact (ne_of_gt (show 0 < 2^m*z by positivity) h₀).elim),
      List.cons_append,timed_succ]
    exact .getA rfl (ih (d := d ^^ f) h)

end BitRace.PlusTrace.Strip
