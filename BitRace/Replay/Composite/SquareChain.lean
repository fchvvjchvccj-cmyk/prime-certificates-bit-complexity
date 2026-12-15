import BitRace.Replay.Composite.SquarePass

/-! 接入有限个固定参数。每个未命中的测试把原帧原封不动交给下一个。 -/
namespace BitRace.Replay.Composite.SquareTest

open Radix Radix.Pre BitRace.Replay.Composite.Affine Columns
noncomputable section

structure Device where
  S : Type
  [fin : Fintype S]
  L : S → Cmd S
  q : S

attribute [instance] Device.fin

variable {B : ℕ}

def dest (D : Device) : Code B → Cmd D.S
  | some (true,.clear true) => .halt false
  | _ => D.L D.q

variable [NeZero B] {n f u N k : ℕ} {P : Test}
    {t : Tree} {xs : List Test} {z : Bits}

def attach (B : ℕ) [NeZero B] (P : Test) (D : Device) : Device where
  S := State (op P B) D.S
  L := control (op P B) D.L (dest D)
  q := entry (op P B) D.S none

def cost (k N : ℕ) := (3*k+3)*(36*N+2)

theorem once (D : Device) (hb : 1 < B) (hk : 0 < k) (he : (B^2)^k = 2^N)
    (hn : n < 2^N) (h : Space N f u) (ht : target P n < 2^N)
    (back : yes P n = false → Runs D.L D.q z (packet N n f u) [] t) :
    Runs (attach B P D).L (attach B P D).q z (packet N n f u) []
      (pad (cost k N) (if yes P n then .halt false else t)) := by
  have hp := pass hb hk he hn h ht
  have hw : 0 < Fintype.card R := by rw [Pre.width]; decide
  have hc : Step (op P B) N (some (decide (limit P < n),.clear (isSq P n)))
      (save n (input f u)) none (save n (input f u)) :=
    copy hn (h.finish (isSq P n))
  rw [cost,show 36*N+2 = 4*Fintype.card R*N+2 by rw [Pre.width]]
  apply hp.dispatch hw hc (dest D)
  have hx : yes P n = (decide (limit P < n) && isSq P n) := rfl
  by_cases hit : yes P n = true
  · left
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp (hx.symm.trans hit)
    rw [h₁,h₂,hit]
    exact ⟨rfl,rfl⟩
  · right
    rw [ite_eq_right hit]
    refine ⟨D.q,?_,back (Bool.eq_false_iff.mpr hit)⟩
    rw [hx] at hit
    cases h₁ : decide (limit P < n) <;> cases h₂ : isSq P n <;>
      first | rfl | simp [h₁,h₂] at hit

def chain (B : ℕ) [NeZero B] (D : Device) : List Test → Device
  | [] => D
  | P::ps => attach B P (chain B D ps)

def tried (n : ℕ) : List Test → ℕ
  | [] => 0
  | P::ps => 1 + if yes P n then 0 else tried n ps

theorem tried_le (n : ℕ) (xs : List Test) : tried n xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons P ps ih => rw [tried,List.length_cons]; split <;> omega

theorem all_miss (h : caught xs n = false) : tried n xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons P ps ih =>
    have hh : yes P n = false ∧ caught ps n = false := by simpa [caught] using h
    simp [tried,hh.1,ih hh.2,add_comm]

theorem runs (D : Device) (hb : 1 < B) (hk : 0 < k) (he : (B^2)^k = 2^N)
    (hn : n < 2^N) (h : Space N f u)
    (ht : ∀ P ∈ xs, target P n < 2^N)
    (back : caught xs n = false → Runs D.L D.q z (packet N n f u) [] t) :
    Runs (chain B D xs).L (chain B D xs).q z (packet N n f u) []
      (pad (tried n xs * cost k N) (if caught xs n then .halt false else t)) := by
  induction xs with
  | nil => rw [tried,zero_mul]; exact back rfl
  | cons P ps ih =>
    rw [chain,tried,add_mul,one_mul,Loader.pad_add]
    have hx : caught (P::ps) n = (yes P n || caught ps n) := rfl
    rw [hx]
    cases h₀ : yes P n with
    | true =>
      have hr := once (chain B D ps) (z := z) (t := t) hb hk he hn h
        (ht P (by simp)) (by simp [h₀])
      simpa [h₀,pad] using hr
    | false =>
      have hr := once (chain B D ps) hb hk he hn h (ht P (by simp))
        (fun _ => ih (fun q hq => ht q (by simp [hq]))
          (fun hc => back (by rw [hx,h₀,hc]; rfl)))
      simpa [h₀] using hr

end
end BitRace.Replay.Composite.SquareTest
