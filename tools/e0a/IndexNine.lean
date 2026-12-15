import IndexCredit
import RaceStreamSupply

/-! 固定 d=9 时精确穷尽所有满阶和半阶包。表中只需穷举小于 38 的素模数。 -/
namespace BitRace.OrbitEnd.Credit.Index

variable {n : ℕ} {L : List Packet} {a : Packet}

def Tight (n : ℕ) := (n:ZMod 3)=2 ∧ (n:ZMod 5)=2 ∧ (n:ZMod 13)=12

def pointsAt (tight : Bool) : ℕ → ℕ
  | 2 => 2
  | 3 => if tight then 1 else 3
  | 5 => if tight then 0 else 2
  | 7 => 5
  | 13 => if tight then 0 else 3
  | 19 => 8
  | 37 => 5
  | _ => 0

theorem orderDvd {h k : ℕ} (p : n^k ≡ 1 [MOD h]) : orderOf (n:ZMod h) ∣ k := by
  rw [orderOf_dvd_iff_pow_eq_one]
  rwa [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at p

theorem exclusions (t : Tight n) (ok : Packet.Valid n 9 a) (lo : Limited n 2 a.h) :
    a.h≠5 ∧ a.h≠13 ∧ (a.h=3 → a.twice=false) := by
  obtain ⟨e,f,g⟩ := t
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have p := ok.2.1.2
    rw [h,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,f] at p
    exact (by decide : ¬(2:ZMod 5)^(2*9)=1) p
  · have le : orderOf (n:ZMod 13)≤2 :=
      Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (by rw [g];decide))
    rw [Limited,h] at lo;omega
  · apply Bool.eq_false_iff.mpr
    intro y
    have p := ok.2.2 y
    rw [h,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,e] at p
    exact (by decide : ¬(2:ZMod 3)^9=1) p

set_option maxRecDepth 4096 in
theorem finiteCheck : ∀ h : Fin 38, ∀ k : Fin 19, ∀ u v : Bool,
    h.val.Prime → k.val ∣ h.val-1 → k.val ∣ 18 → h.val-1 ≤ 2*k.val →
    (u=true → k.val ∣ 9) →
    (v=true → h.val≠5 ∧ h.val≠13 ∧ (h.val=3 → u=false)) →
    (Packet.mk h.val u).points ≤ pointsAt v h.val := by decide +kernel

theorem localBound {v : Bool} (extra : v=true → Tight n)
    (ok : Packet.Valid n 9 a) (lo : Limited n 2 a.h) :
    a.h<38 ∧ a.points ≤ pointsAt v a.h := by
  have p := orderDvd ok.2.1.2
  have k := Nat.le_of_dvd (by decide) p
  have up : a.h<38 := by unfold Limited at lo;omega
  let : Fact a.h.Prime := ⟨ok.1⟩
  have nz := ((ZMod.isUnit_iff_coprime _ _).mpr ok.2.1.1.2.1).ne_zero
  have h := ZMod.orderOf_dvd_card_sub_one nz
  exact ⟨up,finiteCheck ⟨a.h,up⟩ ⟨_,by change orderOf (n:ZMod a.h)<19;omega⟩
    a.twice v ok.1 h p lo (fun y => orderDvd (ok.2.2 y))
    (fun t => exclusions (extra t) ok lo)⟩

def partialSum (v : Bool) (m : ℕ) := ∑ i ∈ Finset.range m, pointsAt v i

theorem tally {v : Bool} (extra : v=true → Tight n) (valid : Good n 9 L)
    (low : ∀ a ∈ L, Limited n 2 a.h) (m : ℕ) (bound : ∀ a ∈ L, m≤a.h) (le : m≤38) :
    partialSum v m + total L ≤ partialSum v 38 := by
  have mono : Monotone (partialSum v) := by
    intro i j le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le) (fun _ _ _ => Nat.zero_le _)
  induction L generalizing m with
  | nil => simp [total];exact mono (by omega)
  | cons a L ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp valid.1
    have ht : Good n 9 L := ⟨tail,fun x hx => valid.2 _ (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨ha,pa⟩ := localBound extra (valid.2 a List.mem_cons_self) (low a List.mem_cons_self)
    have next := ih ht (fun _ h => low _ (List.mem_cons_of_mem _ h)) (a.h+1) (fun x hx => before x hx) ha
    have p := mono (bound a List.mem_cons_self)
    have e : partialSum v (a.h+1)=partialSum v a.h+pointsAt v a.h := Finset.sum_range_succ _ _
    rw [e] at next
    change partialSum v m+(a.points+total L)≤_
    omega

theorem nine (valid : Good n 9 L) (low : ∀ a ∈ L, Limited n 2 a.h) : total L≤28 := by
  have t := tally (v:=false) (by simp) valid low 0 (fun _ _ => Nat.zero_le _) (by decide)
  exact (Nat.le_add_left _ _).trans (t.trans (by decide +kernel))

theorem tightNine (e : Tight n) (valid : Good n 9 L)
    (low : ∀ a ∈ L, Limited n 2 a.h) : total L≤21 := by
  have t := tally (v:=true) (fun _ => e) valid low 0 (fun _ _ => Nat.zero_le _) (by decide)
  exact (Nat.le_add_left _ _).trans (t.trans (by decide +kernel))

end BitRace.OrbitEnd.Credit.Index
