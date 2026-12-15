import BitRace.Replay.SameTrap

/-! 对照 R0003 的 Gap 参数。只核对所需范围、试除结果和底数二，独立于关系表和因子表的取得。 -/

namespace BitRace.Frame.Factor.Half.SameWord
open EF.Criterion EF.Criterion.Mont EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open Dispatch ShortOrder ShortOrder.Prefix.Reuse Marked.MontGuard
open PlusTrace.Solo.MarkedWord

variable {K M n p q r : ℕ} {z : Bits} {S : Type} {e : Lane K ≃ Column (MulDigit.width K)}
  {d : Mont.Ext K}

variable {P : Focus.Pattern K 3} {hk : 3+3 ≤ K}
open StackSaving SquarePart.EndSign
variable {w s i X m : ℕ}


def groups (b : ℕ) := (b/(b.size+5)).sqrt-1
def exponent (b : ℕ) := (b-1)/groups b
def ask (b : ℕ) := 2^exponent b

variable {b : ℕ}

theorem space (hb : 131072 ≤ b) : 5625*(b.size+5) ≤ b := by
  have aux (j : ℕ) (hj : 17 ≤ j) : 5625*(j+1+5) ≤ 2^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ];omega
  have size : 17 < b.size := Nat.lt_size.mpr hb
  have h := Nat.lt_size.mp (show b.size-1<b.size by omega)
  have g := aux (b.size-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤b.size)] at g
  exact g.trans h

theorem cut (hb : 131072 ≤ b) :
    74 ≤ groups b ∧ 2 ≤ ask b ∧ ask b ≤ 2^(b/53) := by
  have q : 75 ≤ (b/(b.size+5)).sqrt :=
    Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr (space hb))
  have lo : 74 ≤ groups b := by unfold groups;omega
  have hi : groups b ≤ b-1 :=
    Nat.sub_le_sub_right ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)) _
  have le : 1 ≤ exponent b := (Nat.le_div_iff_mul_le (by omega : 0<groups b)).mpr (by omega)
  have ub : exponent b ≤ b/53 := Nat.div_le_div (by omega) (by omega) (by decide)
  exact ⟨lo,Nat.pow_le_pow_right (n:=2) (by decide) le,Nat.pow_le_pow_right (by decide) ub⟩

theorem all_units (hb : 131072 ≤ n.size)
    (clean : ∀ d, 1 < d → d ≤ 2^(n.size/53) → ¬ d ∣ n) :
    (∀ x, 0<x → x ≤ ask n.size → x.Coprime n) ∧
    Nat.gcd (∏ x ∈ Finset.Icc 1 (ask n.size), x) n = 1 := by
  have units (x : ℕ) (pos : 0<x) (sm : x ≤ ask n.size) : x.Coprime n := by
    apply Nat.coprime_of_dvd
    intro d hd dvd
    exact clean d hd.one_lt ((Nat.le_of_dvd pos dvd).trans (sm.trans (cut hb).2.2))
  refine ⟨units, Nat.Coprime.prod_left ?_⟩
  intro x hx
  exact units x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2

theorem no_two (bad : (2:ZMod n)^(n-1) ≠ 1) (H : Subgroup (ZMod n)ˣ)
    (size : Nat.card H ∣ n-1) (x : (ZMod n)ˣ) (eq : (x:ZMod n)=2) : x ∉ H := by
  intro mem
  let y : H := ⟨x,mem⟩
  obtain ⟨t,ht⟩ := size
  have one : y^(n-1) = 1 := by rw [ht,pow_mul,pow_card_eq_one',one_pow]
  have g := congrArg (fun z : H => (z.val:ZMod n)) one
  exact bad (by simpa [y,eq] using g)

theorem compare (hb : 131072 ≤ n.size)
    (clean : ∀ d, 1 < d → d ≤ 2^(n.size/53) → ¬ d ∣ n) (h : Challenge n) :
    Nat.gcd (∏ x ∈ Finset.Icc 1 (ask n.size), x) n = 1 ∧
    ∀ H : Subgroup (ZMod n)ˣ, Nat.card H ∣ n-1 →
      ¬ ∀ j, 1≤j → j≤ask n.size → ∃ x ∈ H, (x:ZMod n)=j := by
  refine ⟨(all_units hb clean).2,?_⟩
  intro H size cover
  obtain ⟨x,mem,eq⟩ := cover 2 (by decide) (cut hb).2.1
  exact no_two h.two H size x (by simpa using eq) mem

end BitRace.Frame.Factor.Half.SameWord
