import BitRace.PrefixRace
import BitRace.ReuseOrder

/-! A retained-factor cache and a negative half-power have different
power-request shapes. Neither distinction makes a long power cheap. -/
namespace BitRace.ShortOrder.Prefix.Reuse
variable {n a k : ℕ} {l : List ℕ} {auth save : ℕ → Bool}

theorem memo_success (safe : ∀ q, auth q = true → Nat.Prime q)
    (yes : (Memo.test save auth n a l).yes = true) :
    (test auth n a l).yes = true :=
  dominates safe ((Memo.refines save auth n a l).same.symm.trans yes)

/-- The long annihilating-power premise of PaidPower.steps is absent
here, even though the single remaining exponent can be nearly n. -/
theorem no_paid_half (hn : 2 < n) (ha : 0 < a) (lt : a < n)
    (dv : 2^(k+1) ∣ n-1) (big : Long n (2^(k+1))) (neg : a^((n-1)/2)%n = n-1) :
    let r := test auth n a (List.replicate (k+1) 2 ++ l)
    r.yes = true ∧ ¬ PaidPower n a r.powers := by
  rw [half_trace hn ha lt dv big neg]
  refine ⟨rfl,?_⟩
  rintro ⟨d,hd,_,unit⟩
  have eq : d = (n-1)/2 := List.mem_singleton.mp hd
  rw [eq,Nat.ModEq,neg,Nat.mod_eq_of_lt (by omega : 1 < n)] at unit
  omega

theorem witness :
    let r := test (fun _ => false) 97 5 [2,2,2,2]
    r.yes = true ∧ ¬ PaidPower 97 5 r.powers :=
  no_paid_half (n := 97) (a := 5) (k := 3) (l := []) (auth := fun _ => false)
    (by decide) (by decide) (by decide) (by decide)
    (by unfold Long;decide +kernel) (by decide +kernel)

theorem half_write {m t C : ℕ} (hn : 2 < n) (ha : 0 < a) (lt : a < n)
    (dv : 2^(k+1) ∣ n-1) (big : Long n (2^(k+1))) (neg : a^((n-1)/2)%n = n-1)
    (hb : 65 ≤ n.size) (hc : C ≤ n.size)
    (build : ∀ d ∈ (test auth n a (List.replicate (k+1) 2 ++ l)).powers, d ≤ 2^m)
    (pay : m*n.size ≤ t) : CM.U n.size + C < t := by
  rw [half_trace hn ha lt dv big neg] at build
  have hi : (n-1)/2 ≤ 2^m := build _ List.mem_cons_self
  have len : n.size ≤ m+3 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have : 0 < (2:ℕ)^m := by positivity
    omega
  have h := Nat.mul_le_mul_right n.size len
  nlinarith only [h,pay,hc,CM.U_upper n.size,Nat.mul_le_mul_right n.size hb,
    (show 0 < n.size by omega)]

end BitRace.ShortOrder.Prefix.Reuse
