import CubicParts

/-! 平方链取块与同根阶的合并。下标 i 从零起，对应二进赋值 i+1。 -/
namespace BitRace.CubicGate.Actual.Parts

def piece (C z i : ℕ) := Nat.gcd C (z^(2^i)+1)
def score (i : ℕ) := 3*2^(i+1)+1
variable {C n z i j r : ℕ}

theorem half (h : r ∣ piece C z i) : (z : ZMod r)^(2^i) = -1 := by
  have a := dvd_trans h (Nat.gcd_dvd_right _ _)
  have v := (ZMod.natCast_eq_zero_iff _ _).mpr a
  push_cast at v
  exact eq_neg_iff_add_eq_zero.mpr v

theorem order (rp : r.Prime) (odd : ¬2 ∣ C) (h : r ∣ piece C z i) :
    orderOf (z : ZMod r) = 2^(i+1) := by
  have : Fact r.Prime := ⟨rp⟩
  have hr : 2<r := by
    have f : r≠2 := by intro e; apply odd; rw [←e]; exact dvd_trans h (Nat.gcd_dvd_left _ _)
    have := rp.one_lt
    omega
  have hh := half h
  have top : (z : ZMod r)^(2^(i+1)*1)=1 := by rw [mul_one,pow_succ,pow_mul,hh]; ring
  have d := orderOf_dvd_of_pow_eq_one top
  apply Nat.dvd_antisymm (by simpa using d)
  apply force d
  intro l lp ld dv
  have e := (Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp (lp.dvd_of_dvd_pow ld)
  have bad := orderOf_dvd_iff_pow_eq_one.mp dv
  rw [e,mul_one,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),hh] at bad
  have tt : ((2:ℕ) : ZMod r)=0 := by push_cast; linear_combination -bad
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hr ((ZMod.natCast_eq_zero_iff _ _).mp tt)

theorem disjoint (odd : ¬2 ∣ C) (ne : i≠j) : (piece C z i).Coprime (piece C z j) := by
  by_contra bad
  obtain ⟨r,rp,h,k⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have he := (order rp odd h).symm.trans (order rp odd k)
  exact ne (by have := Nat.pow_right_injective (by decide : 2≤2) he; omega)

theorem roughPiece (dc : C ∣ phi n) (three : ¬3 ∣ C) :
    Rough ⟨piece C z i,score i⟩ := by
  intro r pr dr
  have rc := dvd_trans dr (Nat.gcd_dvd_left _ _)
  have ne : ¬ r ∣ 3 := by
    intro e
    have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp e
    exact three (eq ▸ rc)
  exact block dc pr rc ne _ (half dr)

def extract (C z : ℕ) (I : List ℕ) := I.map fun i => Part.mk (piece C z i) (score i)

theorem fits (odd : ¬2 ∣ C) (I : List ℕ) (nd : I.Nodup) : mass (extract C z I) ∣ C := by
  induction I with
  | nil => simp [mass,extract]
  | cons i is ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    have cp : (piece C z i).Coprime (mass (extract C z is)) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      exact disjoint odd (by intro eq; rw [eq] at no; contradiction)
    exact cp.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (ih tail)

theorem automatic {F d : ℕ} (I : List ℕ) (nd : I.Nodup)
    (split : phi n=F*C) (odd : ¬2 ∣ C) (three : ¬3 ∣ C)
    (fd : F ∣ d) (hd : d ∣ phi n)
    (ok : ∀ i ∈ I, ¬ d ∣ phi n / piece C z i) :
    F*(I.map score).prod ≤ d := by
  have dc : C ∣ phi n := by rw [split]; exact dvd_mul_left _ _
  have cp : 0<C := Nat.pos_of_dvd_of_pos dc (by unfold phi; omega)
  have h := product (extract C z I) split fd hd (fits odd I nd)
  have aux : ∀ u ∈ extract C z I, Valid (phi n) d u := by
    intro u m
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    exact ⟨Nat.gcd_pos_of_pos_left _ cp,ok i hi,roughPiece dc three⟩
  simpa [gain,extract,Function.comp_def] using h aux

theorem aligned {p v d e : ℕ} (h : p ≡ v [MOD d]) (g : p ≡ v [MOD e]) :
    p ≡ v [MOD Nat.lcm d e] := by
  rcases le_total p v with a|a
  · rw [Nat.modEq_iff_dvd' a] at *
    exact Nat.lcm_dvd h g
  apply Nat.ModEq.symm
  exact (Nat.modEq_iff_dvd' a).mpr (Nat.lcm_dvd
    ((Nat.modEq_iff_dvd' a).mp h.symm) ((Nat.modEq_iff_dvd' a).mp g.symm))

theorem joint {K : Type*} [Field K] {u v : K} {p e m : ℕ}
    (a : u^(phi n)=1) (b : v^(phi n)=1) (hu : u^p=u^e) (hv : v^p=v^e)
    (miss : u^m≠1 ∨ v^m≠1) :
    let d := Nat.lcm (orderOf u) (orderOf v)
    d ∣ phi n ∧ p ≡ e [MOD d] ∧ ¬ d ∣ m := by
  have pos : 0<phi n := by unfold phi; omega
  refine ⟨Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_of_pow_eq_one b),
    aligned (eqExp a pos hu) (eqExp b pos hv),?_⟩
  intro dv
  obtain ⟨l,r⟩ := Nat.lcm_dvd_iff.mp dv
  exact miss.elim (fun h => h (orderOf_dvd_iff_pow_eq_one.mp l))
    (fun h => h (orderOf_dvd_iff_pow_eq_one.mp r))

end BitRace.CubicGate.Actual.Parts
