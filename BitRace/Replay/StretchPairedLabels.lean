import BitRace.Replay.StretchPairedNeighbours
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
A label budget for the adjacent-base test. The auxiliary label 16 appears
only when the top power has a spare factor 2. This distinction buys the
factor of two needed in the four-label threshold. No factorization cost
or distribution of multiplicative orders is postulated.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Labels

open Finset

variable {n q : ℕ} {S : Finset ℕ}

def odds (n : ℕ) := (n-1).primeFactors.erase 2

def keys (n : ℕ) := if (n-1)%32=0 then insert 16 (odds n) else odds n

theorem core (h : q∈odds n) : Nat.Prime q ∧ Odd q ∧ q∣n-1 := by
  obtain ⟨ne,t⟩ := mem_erase.mp h
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp t
  exact ⟨pr,pr.odd_of_ne_two ne,d⟩

theorem apart (n : ℕ) : 16∉odds n := fun h =>
  (by decide : ¬Nat.Prime 16) (core h).1

theorem lookup (h : q∈keys n) : q∈odds n ∨ q=16 ∧ (n-1)%32=0 := by
  unfold keys at h
  split at h
  · rename_i test
    exact (mem_insert.mp h).elim (fun e => .inr ⟨e,test⟩) .inl
  exact .inl h

theorem classify (h : q∈keys n) : q=3 ∨ q=5 ∨ q=7 ∨ 11≤q := by
  rcases lookup h with u | ⟨rfl,_⟩
  · obtain ⟨prime,odd,_⟩ := core u
    have too := prime.two_le
    have odd' := Nat.odd_iff.mp odd
    have miss : q≠9 := fun e => (by decide : ¬Nat.Prime 9) (e ▸ prime)
    omega
  omega

theorem divisor (h : q∈keys n) : 0<q ∧ q∣n-1 := by
  rcases lookup h with u | ⟨rfl,d⟩
  · exact ⟨(core u).1.pos,(core u).2.2⟩
  exact ⟨by decide,by omega⟩

theorem radical (n : ℕ) :
    (∏ q ∈ odds n,q) ∣ n-1 ∧ Nat.Coprime 2 (∏ q ∈ odds n,q) := by
  constructor
  · exact (prod_dvd_prod_of_subset _ _ (fun a : ℕ => a)
      (erase_subset 2 (n-1).primeFactors)).trans (Nat.prod_primeFactors_dvd _)
  exact Nat.coprime_prod_right_iff.mpr fun _ h => Nat.coprime_two_left.mpr (core h).2.1

theorem doubled (odd : Odd n) : 2*(∏ q ∈ keys n,q) ∣ n-1 := by
  obtain ⟨d,co⟩ := radical n
  unfold keys
  split
  · rename_i hi
    rw [prod_insert (apart n),← mul_assoc]
    exact (Nat.Coprime.pow_left 5 co).mul_dvd_of_dvd_of_dvd
      (show 32 ∣ n-1 by omega) d
  have := Nat.odd_iff.mp odd
  exact co.mul_dvd_of_dvd_of_dvd (show 2∣n-1 by omega) d

theorem peel {a b : ℕ} (pos : 0<S.card) (ab : a≤b) (ok : ∀q∈S,q=a ∨ b≤q) :
    ∃ T ⊆ S, T.card+1=S.card ∧ a*(∏q∈T,q)≤(∏q∈S,q) ∧ ∀q∈T,b≤q := by
  let x := S.min' (card_pos.mp pos)
  have hit : x∈S := min'_mem _ _
  have ax : a≤x := by have := ok x hit; omega
  refine ⟨S.erase x,erase_subset _ _,card_erase_add_one hit,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ ax).trans (mul_prod_erase S (fun q => q) hit).le
  intro q hq
  obtain ⟨ne,mem⟩ := mem_erase.mp hq
  have lo : x≤q := min'_le S q mem
  have := ok q mem
  omega

theorem growth (m : ℕ) : (12*(m+1+3))^2 ≤ 210*11^(m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ (11:ℕ) (m+1)]
    linarith only [ih,Nat.zero_le m,Nat.zero_le (m^2)]

theorem many (big : 4≤S.card) (ok : ∀q∈S,q=3 ∨ q=5 ∨ q=7 ∨ 11≤q) :
    (12*S.card)^2 ≤ 2*(∏q∈S,q) := by
  obtain ⟨U,su,cu,hu,lu⟩ := peel (S:=S) (by omega) (by decide : 3≤5)
    (fun q h => by have := ok q h;omega)
  obtain ⟨V,sv,cv,hv,lv⟩ := peel (S:=U) (by omega) (by decide : 5≤7)
    (fun q h => by have := ok q (su h);have := lu q h;omega)
  obtain ⟨W,_,cw,hw,lw⟩ := peel (S:=V) (by omega) (by decide : 7≤11)
    (fun q h => by have := ok q (su (sv h));have := lv q h;omega)
  have base : 11^W.card ≤ ∏q∈W,q := by
    simpa only [prod_const] using
      (prod_le_prod₀ (fun _ _ => Nat.zero_le 11) lw : (∏ _q∈W,11) ≤ ∏q∈W,q)
  have step := growth (W.card-1)
  rw [Nat.sub_add_cancel (by omega : 1≤W.card),show W.card+3=S.card by omega] at step
  omega

theorem count (odd : Odd n) (big : 1296≤n) : 12*(keys n).card ≤ n.sqrt := by
  by_cases short : (keys n).card≤3
  · have lo : 36≤n.sqrt := Nat.le_sqrt'.mpr big
    omega
  exact Nat.le_sqrt'.mpr ((many (S:=keys n) (by omega) (fun _ h => classify h)).trans
    ((Nat.le_of_dvd (by omega : 0<n-1) (doubled odd)).trans (Nat.sub_le _ _)))

theorem allowance (odd : Odd n) (big : 1296≤n) :
    45*(2+(keys n).card*(n.sqrt+1)) ≤ 4*n := by
  have lo : 36≤n.sqrt := Nat.le_sqrt'.mpr big
  have small := count odd big
  linarith only [lo,Nat.mul_le_mul_right n.sqrt lo,Nat.sqrt_le' n,
    Nat.mul_le_mul_right (n.sqrt+1) small]

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Labels
