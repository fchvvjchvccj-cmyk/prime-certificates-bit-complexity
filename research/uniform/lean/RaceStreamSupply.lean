import RaceStreamGate

/-! 终检的语义供给与固定模数库的反例。大模数的局部证据仍需实际取得。 -/
namespace BitRace.OrbitEnd
open Finset
variable {p n h : ℕ}

theorem live (ph : 1<h) (cp : n.Coprime h) : 0<orderOf (n:ZMod h) := by
  let : NeZero h := ⟨by omega⟩
  have he : orderOf (n:ZMod h)=orderOf (ZMod.unitOfCoprime n cp) := by
    rw [←orderOf_units,ZMod.coe_unitOfCoprime]
  rw [he]
  exact orderOf_pos _

theorem primeLocal (hp : p.Prime) (ph : 1<h) (cp : p.Coprime h)
    (he : p^2 ≡ 1 [MOD h]) : Local p h := by
  refine ⟨⟨ph,cp,?_⟩,he⟩
  intro q hq hdiv
  have eq := (hp.eq_one_or_self_of_dvd q hdiv).resolve_left hq.ne_one
  subst q
  rcases eq_or_lt_of_le (show 1≤orderOf (p:ZMod h) from live ph cp) with ho|ho
  · refine ⟨0,live ph cp,?_⟩
    have hx := pow_orderOf_eq_one (p:ZMod h)
    rw [←ho,pow_one] at hx
    rw [pow_zero,←ZMod.natCast_eq_natCast_iff,Nat.cast_one]
    exact hx
  exact ⟨1,ho,by rw [pow_one]⟩

theorem supply (hp : p.Prime) : Hit p := by
  have two := hp.two_le
  have he : p^2 ≡ 1 [MOD p+1] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by nlinarith : 1≤p^2)).mpr
    refine ⟨p-1,?_⟩
    have hx : (p+1)*(p-1)+1=p^2 := by
      nlinarith [congrArg (fun t => (p+1)*t) (Nat.sub_add_cancel (by omega : 1≤p))]
    omega
  refine ⟨{p+1},1,0,?_,?_⟩
  · simpa only [mem_singleton,forall_eq] using primeLocal hp (by omega : 1<p+1)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)) he
  have h : p+1≤weight p (p+1) :=
    Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (by omega))
  simp [check,width,two]
  omega

theorem exactness : Hit n ↔ n.Prime := ⟨sound,supply⟩

theorem answer {Y : Prop} (found : Y ↔ n.Prime) {yes : Bool}
    (engine : yes=true ↔ Hit n) : yes=true ↔ Y :=
  engine.trans (exactness.trans found.symm)

theorem squareLocal (hp : p.Prime) (ph : 1<h) (e : p ≡ 1 [MOD h]) : Local (p^2) h := by
  have hn : p^2 ≡ 1 [MOD h] := by simpa using e.pow 2
  have hc : (p^2).Coprime h := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
    change p^2%h=1%h at hn
    rw [hn,Nat.mod_eq_of_lt ph,Nat.gcd_one_left]
  refine ⟨⟨ph,hc,?_⟩,by simpa using hn.pow 2⟩
  intro q hq hd
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  exact ⟨0,live ph hc,by rw [he,pow_zero];exact e⟩

theorem fixed (S : Finset ℕ) (good : ∀ h ∈ S, 1<h) (L : ℕ) :
    ∃ n : ℕ, L<n.size ∧ ¬n.Prime ∧ ∀ h ∈ S, Local n h := by
  let M := S.lcm id
  have hM : M≠0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro h hh
    exact ne_of_gt (lt_trans Nat.zero_lt_one (good h hh))
  obtain ⟨p,hl,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq (2^L) hM (Nat.coprime_one_left M)
  refine ⟨p^2,Nat.lt_size.mpr (hl.le.trans (Nat.le_self_pow (by decide) p)),?_,?_⟩
  · intro pr
    have hm := (pr.eq_one_or_self_of_dvd p (dvd_pow_self _ (by decide))).resolve_left hp.ne_one
    have := hp.one_lt
    nlinarith
  exact fun h hh => squareLocal hp (good h hh) (he.of_dvd (dvd_lcm (f:=id) hh))

end BitRace.OrbitEnd
