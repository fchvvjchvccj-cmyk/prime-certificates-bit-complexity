import RaceDuoSound

/-! 保留原来的首一余数树，确定每一项差值对整个积的整除性。
    需要在有零因子的环上成立，不能仅使用单位等价。 -/

namespace BitRace.PlusTrace.Duo.Free
open Batch Finset
variable {R S : Type} [CommRing R] [CommRing S] {x y a : R} {e i j d : ℕ}


theorem poly (f : ℕ → R) (x : R) (a e : ℕ) :
    monic x (modulus (points f a e)) = ∏ i ∈ range (2^e), (x-f (a+i)) := by
  induction e generalizing a with
  | zero => simp [points,grow,leafVal]
  | succ e ih =>
    change monic x (modulus (branch (points f a e) (points f (a+2^e) e))) = _
    rw [branchVal,ih,ih,pow_succ,mul_two,prod_range_add]
    simp only [add_assoc]

theorem tree (g : ℕ → R) (a e : ℕ) (p : List R) :
    sweep (points g a e) p = ∏ i ∈ range (2^e), value (g (a+i)) p := by
  induction e generalizing a p with
  | zero => simp [points,grow,sweep]
  | succ e ih =>
    change sweep (points g a e) (reduce (modulus (points g a e)) p) *
      sweep (points g (a+2^e) e) (reduce (modulus (points g (a+2^e) e)) p) = _
    rw [ih,ih,pow_succ,mul_two,prod_range_add]
    have h (b : ℕ) (i : ℕ) (hi : i ∈ range (2^e)) :=
      val_reduce (g (b+i)) _ p (Batch.root g b e i (mem_range.mp hi))
    apply congrArg₂ (· * ·)
    · exact prod_congr rfl (h a)
    · simp only [← add_assoc]
      exact prod_congr rfl (h (a+2^e))

def row (f : ℕ → R) (e j : ℕ) := ∏ i ∈ range (side e), (f (giant e j)-f i)

theorem product (f : ℕ → R) (e : ℕ) :
    packet f e = ∏ j ∈ range (side e), row f e j := by
  simp only [packet,tree,val_full,poly,zero_add,row,side]

theorem single (f : ℕ → R) (hi : i<side e) (hj : j<side e) :
    f (giant e j)-f i ∣ packet f e := by
  rw [product]
  exact (dvd_prod_of_mem (fun i => f (giant e j)-f i) (mem_range.mpr hi)).trans
    (dvd_prod_of_mem (row f e) (mem_range.mpr hj))

theorem double {u v : ℕ} (f : ℕ → R) (hi : i<side e) (hj : j<side e)
    (hu : u<side e) (hv : v<side e) (ne : j ≠ v) :
    (f (giant e j)-f i)*(f (giant e v)-f u) ∣ packet f e := by
  have inc : ({j,v} : Finset ℕ) ⊆ range (side e) := by
    simp only [subset_iff,mem_insert,mem_singleton,mem_range]
    rintro l (rfl|rfl) <;> assumption
  have dv := prod_dvd_prod_of_subset _ _ (row f e) inc
  rw [prod_pair ne] at dv
  rw [product]
  exact (mul_dvd_mul (dvd_prod_of_mem (fun i => f (giant e j)-f i) (mem_range.mpr hi))
    (dvd_prod_of_mem (fun i => f (giant e v)-f i) (mem_range.mpr hu))).trans dv

theorem map_zero {a b : R} (f : R →+* S) (dv : a ∣ b) (z : f a=0) : f b=0 := by
  obtain ⟨c,rfl⟩ := dv
  rw [map_mul,z,zero_mul]

end BitRace.PlusTrace.Duo.Free
