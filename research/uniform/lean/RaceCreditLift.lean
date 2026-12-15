import RaceStreamOrbit

/-! 先把素因子轨道升到共同的 d 次幂，再对每个模数独立选择两侧。
    不要求共同的轨道指数，也不计算周期最小值。 -/
namespace BitRace.OrbitEnd.Credit

variable {p q n h d : ℕ}

def Eligible (n d h : ℕ) := Restriction n h ∧ n^(2*d) ≡ 1 [MOD h]

theorem side (a : Eligible n d h) (hp : p.Prime) (e : n=p*q) :
    p^d ≡ 1 [MOD h] ∨ q^d ≡ 1 [MOD h] := by
  obtain ⟨i,_,hi⟩ := a.1.2.2 p hp ⟨q,e⟩
  have he : (n^d)^2 ≡ 1 [MOD h] := by rw [←pow_mul,mul_comm d];exact a.2
  have hx : p^d ≡ (n^d)^(i%2) [MOD h] := by
    calc
      _ ≡ (n^i)^d [MOD h] := hi.pow d
      _ = (n^d)^(i%2+2*(i/2)) := by rw [Nat.mod_add_div,←pow_mul,←pow_mul,mul_comm i]
      _ ≡ (n^d)^(i%2) * 1^(i/2) [MOD h] := by
        rw [pow_add,pow_mul]
        exact (he.pow _).mul_left _
      _ = _ := by simp
  rcases (show i%2=0 ∨ i%2=1 by omega) with h0|h1
  · left;simpa [h0] using hx
  right
  have cp := (a.1.2.1.of_dvd_left (show p ∣ n from ⟨q,e⟩)).pow_left d
  have hm : p^d*1 ≡ p^d*q^d [MOD h] := by simpa [h1,e,mul_pow] using hx
  exact (Nat.ModEq.cancel_left_of_coprime cp.symm hm).symm

theorem lifted (a : Eligible n d h) (hp : p.Prime) (hq : 1<q) (e : n=p*q) :
    weight (n^d) h ∣ (p^d-1)*(q^d-1) := by
  let g := Nat.gcd h (n^d-1)
  have hn : 1 ≤ n^d := Nat.one_le_pow d n (by rw [e];exact Nat.mul_pos hp.pos (by omega))
  have hg : n^d ≡ 1 [MOD g] :=
    ((Nat.modEq_iff_dvd' hn).mpr (Nat.gcd_dvd_right _ _)).symm
  have other {x y : ℕ} (hx : x ≡ 1 [MOD h]) (he : n^d=x*y) (hy : 1≤y) : g ∣ y-1 := by
    have hs := (hx.of_dvd (Nat.gcd_dvd_left h (n^d-1))).mul_right y
    rw [←he,one_mul] at hs
    exact (Nat.modEq_iff_dvd' hy).mp (hg.symm.trans hs)
  have ep : n^d=p^d*q^d := by rw [e,mul_pow]
  have hl := Nat.one_le_pow d p hp.pos
  have hr := Nat.one_le_pow d q (by omega)
  rcases side a hp e with h|h
  · exact Nat.mul_dvd_mul ((Nat.modEq_iff_dvd' hl).mp h.symm) (other h ep hr)
  rw [mul_comm]
  exact Nat.mul_dvd_mul ((Nat.modEq_iff_dvd' hr).mp h.symm)
    (other h (ep.trans (mul_comm _ _)) hl)

theorem witness (two : 2≤n) (hd : 0<d) (bad : ¬ n.Prime) :
    ∃ t : ℕ, 0<t ∧ t<n^d ∧ ∀ h, Eligible n d h → weight (n^d) h ∣ t := by
  have hp := Nat.minFac_prime (show n≠1 by omega)
  obtain ⟨q,e⟩ := Nat.minFac_dvd n
  have hq : 1<q := by
    by_contra! le
    rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
    · simp at e;omega
    · rw [mul_one] at e;exact bad (e.symm ▸ hp)
  have hl := Nat.one_lt_pow hd.ne' hp.one_lt
  have hr := Nat.one_lt_pow hd.ne' hq
  refine ⟨(n.minFac^d-1)*(q^d-1),Nat.mul_pos (by omega) (by omega),?_,
    fun _ a => lifted a hp hq e⟩
  calc
    _ < n.minFac^d*q^d := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    _ = _ := by rw [←mul_pow,←e]

end BitRace.OrbitEnd.Credit
