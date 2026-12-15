import BitRace.EF.Criterion.Tags
import BitRace.EF.Criterion.MontLive

/-! 把底数常驻在每列的第五轨。所有底数位随同主数据逐次搬运，
    栈底仍可存放未读的运算带与后续计算数据。 -/

namespace BitRace.EF.Criterion.Mont

open Sweep MulDigit BitRace.Replay

def wide (K : ℕ) := 5*K+1

abbrev Ext (K : ℕ) := Column (width K) × Digit K ≃ Column (wide K)

theorem ext_exists (K : ℕ) : Nonempty (Ext K) := by
  apply Fintype.card_eq.mp
  have hc (m : ℕ) : Fintype.card (Column m) = 2^m := by
    have he : Fintype.card (Column m) = Fintype.card (Fin m → Bool) :=
      Fintype.card_congr (Equiv.vectorEquivFin Bool m)
    rw [he, Fintype.card_fun]
    simp
  rw [Fintype.card_prod, hc, hc, Fintype.card_fin, ← pow_add, width, wide]
  congr 1
  omega

def digits (K : ℕ) : ℕ → ℕ → List (Digit K)
  | 0, _ => []
  | N+1, v => digit K v :: digits K N (v/2^K)

theorem digits_length (K N v : ℕ) : (digits K N v).length = N := by
  induction N generalizing v with
  | zero => rfl
  | succ N ih => simp [digits, ih]

variable {K N x y n t m B : ℕ} {S : Type} {P : S → Cmd S}
  {e : Lane K ≃ Column (width K)} {d : Ext K} {u a b : Bits} {tree : Tree}

def sheet (e : Lane K ≃ Column (width K)) (d : Ext K) (N x y n t m B : ℕ) :=
  attach d false (rows e N x y n t m) (digits K N B)

theorem sheet_length (e : Lane K ≃ Column (width K)) (d : Ext K) (N x y n t m B : ℕ) :
    (sheet e d N x y n t m B).length = N := by
  simp [sheet,attach,length_rows,digits_length]

def stage (e : Lane K ≃ Column (width K)) (d : Ext K) (N x y n B i : ℕ) :=
  attach d false (Mont.frame e N x y n i) (digits K N B)

theorem staged (e : Lane K ≃ Column (width K)) (d : Ext K)
    (hn : 0 < n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n) (hy : y < 2*n)
    (B i : ℕ) (hi : i < N) :
    let v := both (extend d (Mont.rule e)) (initial K) (stage e d N x y n B i)
    v.2 = stage e d N x y n B (i+1) ∧ (v.1.mark = true ↔ i+1=N) := by
  obtain ⟨hw,hm⟩ := round e hn hR hx hy hi
  have hl : (Mont.frame e N x y n i).length = (digits K N B).length := by
    rw [digits_length, Mont.frame, length_rows]
  simp only [stage,both_attach d (Mont.rule e) _ hl,hw,true_and]
  exact hm

abbrev Body (K : ℕ) := PC (Mont.State K) (wide K)

def body (K : ℕ) : Body K := .enter false (initial K)

theorem resident {ι : Body K → S} {exit : S}
    (h : Connected P (extend d (Mont.rule e)) ι)
    (next : ∀ q : State K, ι (.done q) = if q.mark then exit else ι (body K))
    (hN : 0 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n) (hy : y < 2*n)
    (r : ∀ z : ℕ, z < 2*n → (2^K)^N*z ≡ x*y [MOD n] →
      Runs P exit u (stack (sheet e d N 0 y n z 0 B) a) b tree) :
    Runs P (ι (body K)) u (stack (sheet e d N x y n 0 1 B) a) b
      (timed (N * cost (wide K) N) tree) := by
  obtain ⟨hl,hc⟩ := redc ho hR hx hy
  have hr : Runs P exit u (stack (stage e d N x y n B N) a) b tree := by
    rw [stage,finish _ _ _ (by omega)]
    exact r _ hl hc
  have hs := series (cs := stage e d N x y n B) (done := State.mark)
    h next (staged e d (by omega) hR hx hy B)
    (fun _ _ => sheet_length _ _ _ _ _ _ _ _ _) hr hN
  simpa only [stage, body, sheet, Mont.frame, pow_zero, Nat.div_one, running, Nat.sub_zero] using hs

end BitRace.EF.Criterion.Mont
