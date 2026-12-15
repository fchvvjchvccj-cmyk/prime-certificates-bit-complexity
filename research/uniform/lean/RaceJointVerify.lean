import RaceJointTree

/-! 树只负责安排计算，不信任它给出的指数。树、因子表及余数都是可检查的输入。 -/
namespace BitRace.OrbitEnd.Joint
open Credit PlusTrace

def acceptValues {n : ℕ} : List (ZMod n) → Bool
  | [] => false
  | z::zs => decide (z=2 ∧ ((zs.map (fun t => t-2)).prod.val).Coprime n)

def shared (n H a : ℕ) (L : List ℕ) (t : Tree) :=
  decide (1<H ∧ L.prod=H ∧ (∀ u ∈ L, Nat.Prime u) ∧
    t.keys 1=H::L.map (H/·)) && acceptValues (Tree.run (a:ZMod n) t)

variable {n H a R q j x : ℕ} {L : List ℕ} {t : Tree} {drop : Bool}

theorem full (two : 2≤n) (ok : shared n H a L t=true) : Full n H a L := by
  let : NeZero n := ⟨by omega⟩
  rw [shared,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨big,eq,fac,keys⟩,v⟩ := ok
  rw [Tree.start,keys,List.map_cons,acceptValues,decide_eq_true_eq] at v
  refine ⟨big,eq,fac,v.1,?_⟩
  have h := (ZMod.isUnit_iff_coprime _ _).mpr v.2
  rw [ZMod.natCast_zmod_val,List.map_map,List.map_map] at h
  exact h

def front (n q j x H a R : ℕ) (drop : Bool) (L : List ℕ) (t : Tree) :=
  checkBase n q j x H R drop && shared n H a L t

def verify (n q j x H a R : ℕ) (drop : Bool) (L : List ℕ) (t : Tree) :=
  front n q j x H a R drop L t && decide (n.size≤total (ledger (q^(j+1)) H R drop))

theorem checked (ok : front n q j x H a R drop L t=true) :
    Ready n (q^(j+1)) H R drop := by
  rw [front,Bool.and_eq_true] at ok
  apply ready ok.1
  obtain ⟨base,test⟩ := ok
  simp only [checkBase,decide_eq_true_eq] at base
  exact signs base.2.1 (full base.1 test)

theorem sound (ok : verify n q j x H a R drop L t=true) : n.Prime := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact sufficient (checked ok.1) ok.2

end BitRace.OrbitEnd.Joint
