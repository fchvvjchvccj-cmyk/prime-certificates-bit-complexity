import BitRace.Replay.PackCore

/-! A spare value in each slot prevents both carrying and the
exceptional all-maximal representation of zero modulo B^h-1. -/
namespace BitRace.PowerClass.Shift.Packed
open Finset
variable {h B n j : ℕ} {x : ℕ → ℕ}

def raw (B : ℕ) (x : ℕ → ℕ) (l : ℕ) := ∑ i ∈ range l, x i * B^i

theorem start (B : ℕ) (x : ℕ → ℕ) : raw B x 0 = 0 := by simp [raw]

theorem step (B : ℕ) (x : ℕ → ℕ) (n : ℕ) :
    raw B x (n+1) = raw B x n + x n * B^n := sum_range_succ _ _

theorem fits (small : ∀ i < n, x i < B) : raw B x n < B^n := by
  induction n with
  | zero => rw [start,pow_zero];omega
  | succ m ih =>
    have one := ih (fun i h => small i (by omega))
    have last := small m (by omega)
    rw [step,pow_succ,mul_comm (B^m) B]
    calc
      _ < B^m + x m*B^m := Nat.add_lt_add_right one _
      _ = (x m+1)*B^m := by ring
      _ ≤ B*B^m := Nat.mul_le_mul_right _ last

theorem strict (pos : 0 < n) (small : ∀ i < n, x i + 1 < B) :
    raw B x n < B^n-1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have one := fits (x:=x) (B:=B) (n:=m) (fun i h => by have := small i (by omega);omega)
  have last := small m (by omega)
  have cap : (x m+2)*B^m ≤ B^(m+1) := by
    rw [pow_succ,mul_comm (B^m) B]
    exact Nat.mul_le_mul_right _ last
  rw [step,Nat.succ_eq_add_one]
  rw [add_mul] at cap
  omega

theorem drop (le : j ≤ n) : raw B x n ≡ raw B x j [MOD B^j] := by
  induction n,le using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ m hj ih =>
    rw [step]
    have eq : x m*B^m ≡ 0 [MOD B^j] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow B hj) _)
    simpa only [add_zero] using ih.add eq

def slot (B p j : ℕ) := (p % (B^(j+1))) / B^j

theorem select (big : 0 < B) (small : ∀ i < n, x i < B) (hj : j < n) :
    slot B (raw B x n) j = x j := by
  have short := fits (x:=x) (B:=B) (n:=j+1) (fun i hi => small i (by omega))
  have low := fits (x:=x) (B:=B) (n:=j) (fun i hi => small i (by omega))
  have e : raw B x n % B^(j+1) = raw B x (j+1) % B^(j+1) := drop hj
  rw [slot,e,Nat.mod_eq_of_lt short,step,Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt low,zero_add]

variable [NeZero h]

theorem labelled (x : ZMod h → ℕ) (B : ℕ) :
    pack B x = raw B (fun i => x (i:ZMod h)) h := by
  unfold pack raw
  symm
  apply sum_bij (fun (i : ℕ) _ => (i:ZMod h))
  · intro i _
    exact mem_univ _
  · intro i hi j hj eq
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  · intro i _
    exact ⟨i.val,mem_range.mpr i.val_lt,ZMod.natCast_zmod_val i⟩
  · intro i hi
    rw [ZMod.val_natCast_of_lt (mem_range.mp hi)]

theorem small (x : ZMod h → ℕ) (range' : ∀ i, x i < B) : pack B x < B^h := by
  rw [labelled]
  exact fits fun i _ => range' _

theorem unpack (x : ZMod h → ℕ) (pos : 0 < B) (range' : ∀ i, x i < B) (j : ZMod h) :
    slot B (pack B x) j.val = x j := by
  rw [labelled,select pos (fun i _ => range' _) j.val_lt,ZMod.natCast_zmod_val]

theorem precise {L : ℕ} (x y : ZMod h → ℕ) (a : ∀ i, x i ≤ L) (b : ∀ i, y i ≤ L)
    (limit : h*L^2+1 < B) :
    pack B x * pack B y % (B^h-1) = pack B (cyc x y) := by
  have height (i) := bound x y a b i
  have thin : pack B (cyc x y) < B^h-1 := by
    rw [labelled]
    exact strict (NeZero.pos h) fun i _ => by have := height (i:ZMod h);omega
  exact (show _ = pack B (cyc x y) % (B^h-1) from multiply (by omega : 0<B) x y).trans
    (Nat.mod_eq_of_lt thin)

theorem recover {L : ℕ} (x y : ZMod h → ℕ) (a : ∀ i, x i ≤ L) (b : ∀ i, y i ≤ L)
    (limit : h*L^2+1 < B) (j : ZMod h) :
    slot B (pack B x * pack B y % (B^h-1)) j.val = cyc x y j := by
  rw [precise x y a b limit]
  exact unpack _ (by omega) (fun i => by have := bound x y a b i;omega) _

end BitRace.PowerClass.Shift.Packed
