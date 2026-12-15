import tools.e3.JointRoot
import tools.e3.JointOrder
namespace BitRace.Joint
open Signed Probe Finset

theorem collect {S : Finset ℕ} {v : ℕ → ℕ} {z : ℕ}
    (pr : ∀ r ∈ S, Nat.Prime r) (hit : ∀ r ∈ S, r^v r ∣ z) :
    (∏ r ∈ S, r^v r) ∣ z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    simp only [mem_insert,forall_eq_or_imp] at pr hit
    rw [prod_insert hr]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.prod_right ?_) hit.1 (ih pr.2 hit.2)
    intro i hi
    exact Nat.coprime_pow_primes _ _ pr.1 (pr.2 i hi) (by rintro rfl; contradiction)

/-- 标签指数可取整除总阶的任意幂次，包括全部重数。 -/
theorem sound {n j k : ℕ} {S : Finset ℕ} {v T h : ℕ → ℕ}
    (big : 1<n) (odd : Odd n) (four : 4 ∣ 2^j) (fullP : 2^j ∣ 4*k)
    (co : (4*k).Coprime n) (ne : S.Nonempty)
    (pr : ∀ r ∈ S, Nat.Prime r) (ro : ∀ r ∈ S, Odd r)
    (idx : ∀ r ∈ S, h r * r=k) (power : ∀ r ∈ S, r^v r ∣ 4*k)
    (top : ∀ r ∈ S, D (T r:ZMod n) k=0)
    (nz : (∏ r ∈ S, D (T r:ZMod n) (h r)) ≠ 0)
    (hn : Side (2^j*(∏ r ∈ S, r^v r)) n)
    (cl : Clear (2^j*(∏ r ∈ S, r^v r)) n) : n.Prime := by
  let : NeZero n := ⟨by omega⟩
  have dr (r : ℕ) (hr : r ∈ S) : r ∣ 4*k := by
    rw [← idx r hr]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have st (r : ℕ) (hr : r ∈ S) :
      D (T r:ZMod n) (h r)^2 ∣ D (T r:ZMod n) (h r) :=
    simple (ro r hr) ((ZMod.isUnit_iff_coprime r n).mpr (co.of_dvd_left (dr r hr)))
      (by rw [compose,idx r hr,top r hr])
  obtain ⟨q,d,p,all⟩ := select st nz
  have oq := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr odd).of_dvd_right d)
  let Z := if 4 ∣ q-1 then q-1 else q+1
  have data (r : ℕ) (hr : r ∈ S) : 2^j ∣ Z ∧ r^v r ∣ Z := by
    have good := all r hr
    rw [traceMap,map_natCast] at good
    have hit := congrArg (ZMod.castHom d (ZMod q)) (top r hr)
    rw [traceMap,map_natCast,map_zero,← idx r hr] at hit
    obtain ⟨o,od,b,m,side0⟩ := localOrder p oq (ro r hr)
      ((co.of_dvd_left (dr r hr)).of_dvd_right d) (by rwa [idx r hr]) hit good
    have div := align p.one_lt.le four b side0
    rw [idx r hr] at od
    have no : ¬ o ∣ 4*k/r := by
      rwa [← idx r hr,← mul_assoc,Nat.mul_div_cancel _ (pr r hr).pos]
    exact ⟨b.trans div,(liftOrder (pr r hr) od no (dr r hr) _ (power r hr)).trans div⟩
  obtain ⟨r,hr⟩ := ne
  have cop : (2^j).Coprime (∏ r ∈ S, r^v r) :=
    Nat.Coprime.prod_right fun i hi => (Nat.coprime_two_left.mpr (ro i hi)).pow _ _
  have dz := cop.mul_dvd_of_dvd_of_dvd (data r hr).1
    (collect (v:=v) pr (fun i hi => (data i hi).2))
  apply small big hn _ d p cl
  apply side p.one_lt.le
  unfold Z at dz
  split at dz
  · exact Or.inl dz
  exact Or.inr dz
end BitRace.Joint
