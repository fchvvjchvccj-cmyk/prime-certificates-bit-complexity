import tools.e3.DuoXRaw
namespace BitRace.DualGate

theorem matchVal {x y : ℕ} (hx : 0 < x) (hy : x ≤ y)
    (h : 2^(val x+1) ∣ y-x) : val x = val y := by
  have a : 2^val x ∣ x := Nat.ordProj_dvd x 2
  have e : 2^val x ∣ y := by
    have r := dvd_add (dvd_trans (pow_dvd_pow 2 (show val x ≤ val x+1 by omega)) h) a
    rwa [Nat.sub_add_cancel hy] at r
  have b := (Nat.prime_two.pow_dvd_iff_le_factorization (show y≠0 by omega)).mp e
  apply le_antisymm b
  by_contra! u
  have l := (Nat.prime_two.pow_dvd_iff_le_factorization (show y≠0 by omega)).mpr
    (show val x+1 ≤ val y from u)
  have i := Nat.dvd_sub l h
  rw [show y-(y-x)=x by omega] at i
  have t : val x+1 ≤ val x := (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mp i
  omega

/-- 同一个非分裂根的一次顶层检查就能恢复两侧赋值。 -/
theorem single {E : Type} [Field E] {p n : ℕ} {g : E}
    (hp : 1 < p) (po : Odd p) (le : p ≤ n) (ng : g≠0)
    (full : val (orderOf g)=val (p^2-1)) (top : g^n=g^p) :
    val (p-1)=val (n-1) ∧ val (p+1)=val (n+1) := by
  have h : orderOf g ∣ n-p := by
    apply orderOf_dvd_of_pow_eq_one
    apply mul_left_cancel₀ (pow_ne_zero p ng)
    rw [← pow_add,Nat.add_sub_of_le le,top,mul_one]
  have z : 2^val (orderOf g) ∣ n-p := dvd_trans (Nat.ordProj_dvd _ 2) h
  rw [full,show p^2-1=(p-1)*(p+1) by
    rw [Nat.sub_mul,one_mul,pow_two,mul_add,mul_one];omega] at z
  have k : val ((p-1)*(p+1))=val (p-1)+val (p+1) := by
    unfold val
    rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  rw [k] at z
  rw [Nat.odd_iff] at po
  have i : 1 ≤ val (p-1) := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p-1≠0)).mp
    (by rw [pow_one];omega)
  have j : 1 ≤ val (p+1) := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
    (by rw [pow_one];omega)
  constructor
  · apply matchVal (by omega) (by omega)
    rw [show n-1-(p-1)=n-p by omega]
    exact (pow_dvd_pow 2 (by omega)).trans z
  apply matchVal (by omega) (by omega)
  rw [show n+1-(p+1)=n-p by omega]
  exact (pow_dvd_pow 2 (by omega)).trans z

end BitRace.DualGate
