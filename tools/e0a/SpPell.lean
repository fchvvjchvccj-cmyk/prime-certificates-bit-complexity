import SpOdd
namespace BitRace.Sp
open Sq

theorem pell {k a : ℕ} (hk : 3≤k) (ka : k=2*a) (i : ℕ) :
    V k i=2*(V k i/2) ∧ (V k i/2)^2=(a^2-1)*U k i^2+1 := by
  have ev : 2 ∣ V k i := by
    induction i using Nat.twoStepInduction with
    | zero => exact dvd_refl _
    | one => exact ⟨a,ka⟩
    | more i h _ => exact (Nat.dvd_add_left h).mp (zeroK (sv hk) ⟨a,ka⟩ i)
  have x := det hk i
  have r : V k i=2*(V k i/2) := by omega
  rw [r] at x
  rw [show k^2=(2*a)^2 by rw [ka]] at x
  refine ⟨r,?_⟩
  have b : 1≤a^2 := by nlinarith
  nlinarith [congrArg (· * U k i^2) (Nat.sub_add_cancel b)]

theorem fundamental {a x y : ℕ} (ha : 4≤a) (hy : 1≤y) (e : x^2=(a^2-1)*y^2+1) :
    a≤x ∧ (a-1)^2<a^2-1 ∧ a^2-1<a^2 := by
  have h : 1≤a^2 := by nlinarith
  have z := Nat.sub_add_cancel h
  have u := Nat.mul_le_mul_left (a^2-1) (show 1≤y^2 by nlinarith)
  have := Nat.sub_add_cancel (by omega : 1≤a)
  constructor
  · nlinarith
  constructor
  · nlinarith
  omega

/-- 外部定理只需这一种情形，保留两个偶下标。 -/
def Quartic : Prop := ∀ a x y : ℕ, 4≤a → 1<y → x^2=(a^2-1)*y^4+1 →
    y^2=U (2*a) 2 ∨ y^2=U (2*a) 4

theorem first (tv : Quartic) {k j y : ℕ} (hk : 3≤k) (e : 8 ∣ k)
    (odd : ¬2 ∣ j) (sq : U k j=y^2) : j=1 := by
  let a := k/2
  have ka : k=2*a := by unfold a;omega
  have p := (pell hk ka j).2
  rw [sq,←pow_mul] at p
  have s : StrictMono (U k) := strictMono_nat_of_lt_succ (inc hk (by decide : 0<1))
  by_contra h
  have v : 1<y^2 := sq ▸ (show U k 1<U k j from s (by omega))
  have t := tv a _ y (by omega) (by nlinarith) p
  rw [←sq,←ka] at t
  rcases t with g|g <;> have := s.injective g <;> omega

theorem every (tv : Quartic) (tri : ∀ z y : ℕ, 1<z → z^4=3*y^2+1 → False)
    (t : ℕ) : Plus.Clean (3*t^2) := by
  by_cases et : 2 ∣ t
  · intro a k d _ hk de lt p
    have od := pathOdd p hk de rfl lt
    obtain ⟨j,_,eq⟩ := rep p
    have ei : 2 ∣ j+1 := by
      have dv : 2 ∣ U k (j+1) := (Nat.prime_two.dvd_mul.mp (by rw [←eq];exact dvd_mul_of_dvd_right (dvd_pow et (by decide)) _)).resolve_left od
      by_contra no
      exact (by decide : ¬2 ∣ 1) ((oddK (su hk) ((by decide : 2 ∣ 8).trans (eig hk de od)) no).mp dv)
    have f : ¬4 ∣ j+1 := fun di => noFour hk de od (by omega) di eq.symm
    have h : ¬3 ∣ j+1 := fun di => noThree hk de od (by omega) ei f di eq.symm
    obtain ⟨m,hm⟩ := ei
    rw [hm] at f h eq
    obtain ⟨x,y,z,r,sq,v⟩ := last hk de od (by omega) h eq.symm
    have i := first tv hk (eig hk de od) (by omega) sq
    rw [r] at de
    rw [i] at v
    change k=3*y^2 at v
    exact tri z y (by by_contra! e;interval_cases z <;> norm_num at de;omega) (by nlinarith)
  intro a k d _ hk de lt p
  obtain ⟨j,_,eq⟩ := rep p
  obtain ⟨od,oi,_,x,_,sq,_⟩ := oddShape hk de et eq.symm
  have h := first tv hk (eig hk de od) oi sq
  rw [h,show U k 1=1 from rfl,mul_one] at eq
  omega
end BitRace.Sp
