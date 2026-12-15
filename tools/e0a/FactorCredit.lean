import RaceCreditSum

/-! 对任一已知素因子，所有局部证据共享同一整除上界，无须对齐指数。 -/
namespace BitRace.OrbitEnd.Credit

variable {n h p d k : ℕ} {L : List Packet}

theorem fromPower {j : ℕ} (hp : p.Prime) (e : p ≡ n^j [MOD h])
    (u : n^k ≡ 1 [MOD h]) : h ∣ p^k-1 := by
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow k p hp.one_lt.le)).mp
  apply Nat.ModEq.symm
  apply (e.pow k).trans
  rw [←pow_mul,mul_comm,pow_mul]
  simpa using u.pow j

theorem smallWeight (two : 2≤n) (hp : p.Prime) (dv : p ∣ n) (a : Eligible n d h) :
    weight (n^d) h ∣ (p^(2*d)-1)*(p^d-1) := by
  obtain ⟨i,_,e⟩ := a.1.2.2 p hp dv
  refine Nat.mul_dvd_mul (fromPower hp e a.2) (fromPower hp (e.of_dvd (Nat.gcd_dvd_left _ _)) ?_)
  exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow d n (by omega))).mpr (Nat.gcd_dvd_right _ _)).symm

theorem factorBound (two : 2≤n) (hd : 0<d) (hp : p.Prime) (dv : p ∣ n) (valid : Good n d L) :
    2^total L < p^(3*d) := by
  obtain ⟨lo,hi⟩ := product valid two (fun _ a => smallWeight two hp dv a)
  have t := Nat.one_lt_pow (show 2*d≠0 by omega) hp.one_lt
  have u := Nat.one_lt_pow hd.ne' hp.one_lt
  refine (lo.trans (Nat.le_of_dvd (by exact Nat.mul_pos (by omega) (by omega)) hi)).trans_lt ?_
  rw [show 3*d=2*d+d by omega,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)

theorem scoreLimit (two : 2≤n) (hd : 0<d) (hp : p.Prime) (dv : p ∣ n) (valid : Good n d L) :
    total L < 3*d*p.size := by
  have hi := (factorBound two hd hp dv valid).trans_le
    (Nat.pow_le_pow_left (Nat.lt_size_self p).le (3*d))
  rw [←pow_mul,mul_comm p.size] at hi
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hi

theorem mersenneUnit {a : Packet} {b : ℕ} (hn : n+1=2^b) (two : 2≤n)
    (hp : p.Prime) (dv : p ∣ n) (ha : Packet.Valid n 1 a) :
    a.unit ∣ (p-1)^2 := by
  have pos : 0<b := by
    by_contra! h
    rw [show b=0 by omega,pow_zero] at hn
    omega
  have ev : 2 ∣ n+1 := hn.symm ▸ dvd_pow_self _ pos.ne'
  have h1 : a.h ∣ n-1 := by
    have t : (n-1)*(n+1)=n^2-1 := by
      symm
      apply Nat.sub_eq_of_eq_add
      nlinarith [congrArg (fun z => z*(n+1)) (Nat.sub_add_cancel (by omega : 1≤n))]
    have eq : n^2 ≡ 1 [MOD a.h] := ha.2.1.2
    have d := (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 n (by omega))).mp eq.symm
    rw [←t] at d
    rcases ha.1.dvd_mul.mp d with l|l
    · exact l
    rw [hn] at l
    have e := (Nat.prime_dvd_prime_iff_eq ha.1 Nat.prime_two).mp (ha.1.dvd_of_dvd_pow l)
    rw [e];omega
  obtain ⟨i,_,e⟩ := ha.2.1.1.2.2 p hp dv
  have one := ((Nat.modEq_iff_dvd' (by omega : 1≤n)).mpr h1).symm
  have d : a.h ∣ p-1 := by simpa using fromPower hp e (k:=1) (by simpa using one)
  unfold Packet.unit
  split
  · exact pow_dvd_pow_of_dvd d 2
  exact d.trans (dvd_pow_self _ (by decide))

theorem mersenneBound {b : ℕ} (hn : n+1=2^b) (two : 2≤n)
    (hp : p.Prime) (dv : p ∣ n) (valid : Good n 1 L) : 2^total L ≤ (p-1)^2 := by
  have all : (L.map Packet.unit).prod ∣ (p-1)^2 := by
    induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨before,tail⟩ := List.pairwise_cons.mp valid.1
      have ha := valid.2 a List.mem_cons_self
      have ht : Good n 1 L := ⟨tail,fun x hx => valid.2 x (List.mem_cons_of_mem _ hx)⟩
      have cp : a.unit.Coprime (L.map Packet.unit).prod := by
        apply independent
        intro x hx
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        exact Packet.separate ha (ht.2 _ hu) (before u hu).ne
      exact cp.mul_dvd_of_dvd_of_dvd (mersenneUnit hn two hp dv ha) (ih ht)
  obtain ⟨lo,_⟩ := product valid two (fun _ a => smallWeight two hp dv a)
  have := hp.one_lt
  exact lo.trans (Nat.le_of_dvd (by have : 0<p-1 := by omega
                                    positivity) all)

end BitRace.OrbitEnd.Credit
