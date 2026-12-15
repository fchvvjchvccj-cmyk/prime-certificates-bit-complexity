import BitRace.Replay.Composite.Reach
import BitRace.EF.Criterion.Decision

/-! 可选交叉核验入口。第二个导入来自 E0a 的 R0188。 -/
namespace BitRace.Replay.Composite.Joint

open BitRace.EF.Criterion BitRace.EF.Criterion.LargeOrder
open BitRace.Replay.Composite.Affine Radix
noncomputable section

variable {n a f u : ℕ} {l : List ℕ}

theorem core : Radix.result f u = LargeOrder.hit f u :=
  Bool.eq_iff_iff.mpr (Digits.test_iff.trans LargeOrder.hit_iff.symm)

theorem checked (hd : f ∣ n-1) :
    Pre.output n f = LargeOrder.hit f ((n-1)/f) := by
  rw [Pre.output,ite_eq_left (Nat.mod_eq_zero_of_dvd hd),core]

/-- 仅替换原判据的判别式。因子认证、模幂、剥除、立方门槛和互素性检查都保留。 -/
def attemptChecked (n a : ℕ) (l : List ℕ) :=
  if 0 < a ∧ a < n ∧ (Binary.compute n a (n-1)).1 = 1 then
    let v := strip n a l 1 1
    decide (n < v.1 ^ 3 ∧ n.Coprime v.2 ∧ Pre.output n v.1 = false)
  else false

theorem equivalent (hl : Certified n l) : attemptChecked n a l = true ↔ Pass n a := by
  rw [← attempt_iff hl,attemptChecked,attempt,Binary.value]
  split
  next h =>
    obtain ⟨ha,ha',he⟩ := h
    have hd := (stripped hl ha ha' he).1
    simp only [checked hd]
  next => rfl

variable {K m : ℕ} {V : Type} [Fintype V] (e : Addr (Pre.StatePC (base K) V) ≃ Fin (m+1))

/-- 在实际剥除返回的 F 上，九轨机的两个出口与 E0a 的位完全一致。 -/
theorem verify (hK : 0 < K) (hl : Certified n l) (ha : 0 < a) (ha' : a < n)
    (he : a^(n-1)%n = 1) (hs : f = (strip n a l 1 1).1)
    {L : V → Cmd V} {q : V} {tape : Bits} {t : Tree}
    (back : LargeOrder.hit f ((n-1)/f) = false →
      Runs L q tape (Pre.packet (height K n.size) n f ((n-1)/f)) [] t)
    (c : Bits) (fuel : ℕ) :
    loop (compile e (Pre.table (base K) L q) false) false fuel
      (e (active (entry (Pre.machine (base K)) V (true,.init)))) tape c
      (Pre.packet (height K n.size) n f 0) [] [] =
      let z : Tree := if LargeOrder.hit f ((n-1)/f) then .halt false else t
      if Pre.cost K n.size n f + z.time c + 1 ≤ fuel then some (z.accept c,[]) else none := by
  have hd : f ∣ n-1 := hs.symm ▸ (stripped hl ha ha' he).1
  have hf := Nat.pos_of_dvd_of_pos hd (by omega)
  have hu := Nat.le_of_dvd (by omega : 0 < n-1) hd
  rw [← checked hd] at back ⊢
  exact Pre.verify e hK hf (by omega) back c fuel

#print axioms equivalent
#print axioms verify

end
end BitRace.Replay.Composite.Joint
