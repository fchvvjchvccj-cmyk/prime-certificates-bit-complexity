import RaceCreditTrace

/-! 只需在某一个素因子上出现指定阶。其余局部轨道证据约束所有素因子，
    因此可以和它合并。不能直接拼接两个各自只保证存在性的阶证书。 -/
namespace BitRace.OrbitEnd.Credit
open PlusTrace

def Anchor (n F : ℕ) :=
  1<F ∧ F ∣ n-1 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ F ∣ p-1

def seed (F : ℕ) : Packet := ⟨F,true⟩

variable {n F p q d j : ℕ} {L : List Packet}

theorem root (two : 2≤n) (prime : q.Prime) (div : q^(j+1) ∣ n-1) (x : ZMod n)
    (ne : x^(q^j)≠1) (eq : (x^(q^j))^q=1) : Anchor n (q^(j+1)) := by
  let : NeZero n := ⟨by omega⟩
  have cp : q.Coprime n := ((Nat.coprime_self_sub_left (by omega : 1≤n)).mpr
    (Nat.coprime_one_left n)).of_dvd_left ((dvd_pow_self q (Nat.succ_ne_zero j)).trans div)
  obtain ⟨p,hp,dv,hit⟩ := Solo.witness cp _ ne eq
  let : Fact p.Prime := ⟨hp⟩
  let g := ZMod.castHom dv (ZMod p)
  change g (x^(q^j))≠1 at hit
  rw [map_pow] at hit
  have he : g x^(q^(j+1))=1 := by rw [pow_succ,pow_mul,←map_pow,←map_pow,eq,map_one]
  have nz : g x≠0 := by
    intro h
    rw [h,zero_pow (by have := prime.pos;positivity)] at he
    exact zero_ne_one he
  have hf : q^(j+1) ∣ orderOf (g x) := by
    apply Solo.force prime (r:=1) (s:=1)
    · rw [one_mul,pow_one,←pow_succ]
      exact orderOf_dvd_of_pow_eq_one he
    · rw [one_mul]
      exact fun h => hit (orderOf_dvd_iff_pow_eq_one.mp h)
  exact ⟨Nat.one_lt_pow (by omega : j+1≠0) prime.one_lt,div,p,hp,dv,
    hf.trans (ZMod.orderOf_dvd_card_sub_one nz)⟩

theorem liftOne (hx : 1<p) (hf : F ∣ p-1) (d : ℕ) : F ∣ p^d-1 := by
  have he : p ≡ 1 [MOD F] := ((Nat.modEq_iff_dvd' hx.le).mpr hf).symm
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow d p hx.le)).mp
  simpa using (he.pow d).symm

theorem mixed (two : 2≤n) (hd : 0<d) (base : Anchor n F)
    (valid : Good n d L) (cop : ∀ a ∈ L, F.Coprime a.h)
    (score : n.size*d ≤ total (seed F::L)) : n.Prime := by
  by_contra bad
  obtain ⟨big,div,p,hp,dv,hf⟩ := base
  obtain ⟨q,e⟩ := dv
  have hq : 1<q := by
    by_contra! le
    rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
    · simp at e;omega
    · rw [mul_one] at e;exact bad (e.symm ▸ hp)
  have hqf : F ∣ q-1 := by
    have h : p ≡ 1 [MOD F] := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hf).symm
    have he : n ≡ q [MOD F] := by simpa [←e] using h.mul_right q
    exact (Nat.modEq_iff_dvd' hq.le).mp (((Nat.modEq_iff_dvd' (by omega : 1≤n)).mpr div).trans he)
  let t := (p^d-1)*(q^d-1)
  have hf2 : F^2 ∣ t := by
    rw [sq]
    exact Nat.mul_dvd_mul (liftOne hp.one_lt hf d) (liftOne hq hqf d)
  have hl := Nat.one_lt_pow hd.ne' hp.one_lt
  have hr := Nat.one_lt_pow hd.ne' hq
  have pos : 0<t := Nat.mul_pos (by omega) (by omega)
  have small : t<n^d := by
    rw [e,mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  obtain ⟨bound,prod⟩ := product (t:=t) valid two (fun _ a => lifted a hp hq e)
  have cp : (F^2).Coprime (L.map Packet.unit).prod := by
    apply independent
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h := (cop a ha).pow_left 2
    unfold Packet.unit
    split
    · exact h.pow_right _
    · exact h
  have lowerF : 2^(seed F).points≤F^2 := Packet.lower (show 0<(seed F).h by
    change 0<F;omega)
  apply small.not_ge
  calc
    n^d ≤ (2^n.size)^d := Nat.pow_le_pow_left (Nat.lt_size_self n).le _
    _ = 2^(n.size*d) := (pow_mul _ _ _).symm
    _ ≤ 2^total (seed F::L) := Nat.pow_le_pow_right (by decide) score
    _ = 2^(seed F).points*2^total L := pow_add _ _ _
    _ ≤ F^2*(L.map Packet.unit).prod := Nat.mul_le_mul lowerF bound
    _ ≤ t := Nat.le_of_dvd pos (cp.mul_dvd_of_dvd_of_dvd hf2 prod)

end BitRace.OrbitEnd.Credit
