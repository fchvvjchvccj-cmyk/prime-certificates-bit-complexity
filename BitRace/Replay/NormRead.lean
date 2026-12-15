import BitRace.Replay.NormPattern

/-! 首读整数时保存到 A，同时标记是否取得模十九的局部结论。两条出口都要继续核验。 -/

namespace BitRace.NormOrbit.Nineteen
open Replay Replay.Composite

theorem order_nine {t : ℕ} (cop : ¬3 ∣ t) :
    IsPrimitiveRoot ((↑(4^t+475 : ℕ)):ZMod 19) 9 := by
  have base : IsPrimitiveRoot (4:ZMod 19) 9 := by
    rw [IsPrimitiveRoot.iff (by decide)]
    constructor
    · decide
    · intro i lo hi
      interval_cases i <;> decide
  have ht := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr cop).symm
  rw [Nat.cast_add,show (↑(475:ℕ):ZMod 19)=0 by decide,add_zero,Nat.cast_pow,Nat.cast_ofNat]
  exact base.pow_of_coprime t (ht.pow_right 2)

theorem orbit {n : ℕ} (h : hit n.bits=true) :
    n.Coprime 19 ∧ IsPrimitiveRoot (n:ZMod 19) 9 ∧
      ∀ p : ℕ, p.Prime → p ∣ n → ∃ i < 9, n^i ≡ p [MOD 19] := by
  obtain ⟨t,ht,ne,rfl⟩ := (recognize _).mp h
  have cp : (4^t+475).Coprime 19 :=
    ((Nat.coprime_add_iff_left (by decide : 19 ∣ 475)).mpr
      ((by decide : Nat.Coprime 19 4).pow_right t)).symm
  have cy : Nat.Coprime 5 (4^t+475) :=
    (Nat.coprime_add_iff_left (by decide : 5 ∣ 475)).mpr
      ((by decide : Nat.Coprime 5 4).pow_right t)
  have unit : IsUnit ((5:ℤ):ZMod (4^t+475)) := by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime _ _).mpr cy
  have odd : Odd (4^t+475) := by
    have dv := dvd_trans (by decide : 2 ∣ (4:ℕ)) (dvd_pow_self 4 (by omega : t ≠ 0))
    exact Nat.odd_iff.mpr (by omega)
  refine ⟨cp,order_nine ne,?_⟩
  apply restricts (x:=(2:ℤ)^t) (y:=5) (by decide : Nat.Prime 19)
    (by decide) odd cp unit _ (order_nine ne)
  have e := ZMod.natCast_self (4^t+475)
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at e
  rw [show disc 19 = -19 by decide]
  push_cast
  rw [← pow_mul,mul_comm t,pow_mul,show (2:ZMod (4^t+475))^2=4 by norm_num]
  linear_combination e

variable {S : Type} (L : S → Cmd S) (go : Bool → S)

abbrev State (S : Type) := Screen.State Phase S

def table : State S → Cmd (State S)
  | .inl s => Screen.lift (L s)
  | .inr (.inl q) => .read fun
    | none => .inl (go (decide (q = .done true)))
    | some b => .inr (.inr (.inl (b,step q b)))
  | .inr (.inr (.inl (b,q))) => .putA b (.inr (.inl q))
  | .inr (.inr (.inr _)) => .halt false

theorem enter {s : S} {x a b : Bits} {t : Tree} (h : Runs L s x a b t) :
    Runs (table L go) (.inl s) x a b t := by
  induction h with
  | halt h => exact .halt (by rw [table,h];rfl)
  | read h _ ih => exact .read (by rw [table,h];rfl) ih
  | toss h _ _ ihl ihr => exact .toss (by rw [table,h];rfl) ihl ihr
  | putA h _ ih => exact .putA (by rw [table,h];rfl) ih
  | putB h _ ih => exact .putB (by rw [table,h];rfl) ih
  | getA h _ ih => exact .getA (by rw [table,h];rfl) ih
  | getB h _ ih => exact .getB (by rw [table,h];rfl) ih

theorem scan (x a b : Bits) (q : Phase) (t : Tree)
    (r : Runs L (go (decide (x.foldl step q = .done true))) [] (x.reverse ++ a) b t) :
    Runs (table L go) (.inr (.inl q)) x a b (Screen.load x t) := by
  induction x generalizing a q with
  | nil => exact .read rfl (enter L go r)
  | cons d x ih =>
    refine .read rfl (.putA rfl ?_)
    rw [List.reverse_cons,List.append_assoc] at r
    exact ih (d::a) (step q d) r

theorem run (n : ℕ) (t : Tree)
    (r : Runs L (go (hit n.bits)) [] n.bits.reverse [] t) :
    Runs (table L go) (.inr (.inl .start)) n.bits [] [] (Screen.load n.bits t) ∧
    ∀ c, (Screen.load n.bits t).time c = t.time c + 2*n.size+1 ∧
      (Screen.load n.bits t).accept c = t.accept c := by
  refine ⟨scan L go _ _ _ _ _ (by simpa [hit] using r),?_⟩
  intro c
  rw [← Nat.size_eq_bits_len]
  have g := Screen.load_cost n.bits t c 0
  exact ⟨g.1,g.2.1⟩

end BitRace.NormOrbit.Nineteen
