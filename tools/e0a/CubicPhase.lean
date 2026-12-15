import CubicExtract

/-! 用 n 的三次单位根把同一层拆成三个互素块。 -/
namespace BitRace.CubicGate.Actual.Parts
variable {n C z i j u v r : ℕ}

def layer (C n z i u : ℕ) := Nat.gcd C (z^(2^i)+n^u)

theorem subpiece (dc : C ∣ phi n) :
    layer C n z i u ∣ piece C (z^3) i := by
  have c : layer C n z i u ∣ C := Nat.gcd_dvd_left _ _
  have h : z^(2^i)+n^u ≡ 0 [MOD layer C n z i u] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
  have e := ((cube dc).of_dvd c).pow u
  rw [one_pow,← pow_mul,mul_comm,pow_mul] at e
  apply Nat.dvd_gcd c
  apply Nat.modEq_zero_iff_dvd.mp
  let x := z^(2^i)
  let y := n^u
  have f : x^3+y^3 ≡ 0 [MOD layer C n z i u] := by
    have d : (x+y)*(x^2+y^2) ≡ 0 [MOD layer C n z i u] := by
      simpa using h.mul_right (x^2+y^2)
    have g : (x+y)*(x*y) ≡ 0 [MOD layer C n z i u] := by
      simpa using h.mul_right (x*y)
    rw [show (x+y)*(x^2+y^2)=x^3+y^3+(x+y)*(x*y) by ring] at d
    exact (show x^3+y^3 ≡ x^3+y^3+(x+y)*(x*y) [MOD layer C n z i u] by
      simpa using g.symm.add_left (x^3+y^3)).trans d
  rw [← pow_mul,mul_comm,pow_mul]
  exact (e.symm.add_left _).trans f

theorem distinct (dc : C ∣ phi n) (odd : ¬2 ∣ C) (three : ¬3 ∣ C)
    (a : u<3) (b : v<3) (ne : (i,u)≠(j,v)) :
    (layer C n z i u).Coprime (layer C n z j v) := by
  by_contra bad
  obtain ⟨r,pr,dr,er⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have he := (order pr odd (dvd_trans dr (subpiece dc))).symm.trans
    (order pr odd (dvd_trans er (subpiece dc)))
  have ij : i=j := by have := Nat.pow_right_injective (by decide : 2≤2) he; omega
  subst j
  have rc := dvd_trans dr (Nat.gcd_dvd_left _ _)
  have nv : n^u ≡ n^v [MOD r] := by
    have d := Nat.modEq_zero_iff_dvd.mpr (dvd_trans dr (Nat.gcd_dvd_right _ _))
    have g := Nat.modEq_zero_iff_dvd.mpr (dvd_trans er (Nat.gcd_dvd_right _ _))
    exact Nat.ModEq.add_left_cancel' _ (d.trans g.symm)
  have nc : (n : ZMod r)≠1 := by
    intro e
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans rc dc)
    unfold phi at h
    push_cast at h
    rw [e] at h
    have tr : r ∣ 3 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      linear_combination h
    have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp tr
    exact three (eq ▸ rc)
  have : Fact r.Prime := ⟨pr⟩
  have t := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((cube dc).of_dvd rc)
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr nv
  push_cast at t e
  have m := eqExp t (by decide) e
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one t) with g|g
  · have h := pow_orderOf_eq_one (n : ZMod r)
    rw [g,pow_one] at h
    exact nc h
  rw [g] at m
  change u%3=v%3 at m
  rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at m
  exact ne (by rw [m])

def slices (C n z : ℕ) (I : List (ℕ × ℕ)) :=
  I.map fun e => Part.mk (layer C n z e.1 e.2) (score e.1)

theorem fitLayers (dc : C ∣ phi n) (odd : ¬2 ∣ C) (three : ¬3 ∣ C)
    (I : List (ℕ × ℕ)) (nd : I.Nodup) (small : ∀ e ∈ I, e.2<3) :
    mass (slices C n z I) ∣ C := by
  induction I with
  | nil => simp [mass,slices]
  | cons i is ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    have cp : (layer C n z i.1 i.2).Coprime (mass (slices C n z is)) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      refine distinct dc odd three (small i List.mem_cons_self)
        (small j (List.mem_cons_of_mem _ hj)) ?_
      simpa using (show i≠j by intro e; exact no (e.symm ▸ hj))
    exact cp.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _)
      (ih tail (fun e he => small e (List.mem_cons_of_mem _ he)))

theorem credit {F d : ℕ} (split : phi n=F*C) (odd : ¬2 ∣ C) (three : ¬3 ∣ C)
    (I : List (ℕ × ℕ)) (nd : I.Nodup) (small : ∀ e ∈ I, e.2<3)
    (fd : F ∣ d) (hd : d ∣ phi n)
    (ok : ∀ e ∈ I, ¬ d ∣ phi n / layer C n z e.1 e.2) :
    F*gain (slices C n z I) ≤ d := by
  have dc : C ∣ phi n := by rw [split]; exact dvd_mul_left _ _
  have cp : 0<C := Nat.pos_of_dvd_of_pos dc (by unfold phi; omega)
  apply product _ split fd hd (fitLayers dc odd three I nd small)
  intro u h
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  refine ⟨Nat.gcd_pos_of_pos_left _ cp,ok e he,?_⟩
  intro r pr dv
  exact roughPiece dc three r pr (dvd_trans dv (subpiece dc))

end BitRace.CubicGate.Actual.Parts
