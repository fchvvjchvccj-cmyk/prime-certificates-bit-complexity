import SqTail
import SqOff
namespace BitRace.Sq
variable {d k i t : ℕ}

theorem threeCase (hk : 3≤k) (de : d^2=k+1) (ed : 2 ∣ d) (th : 3 ∣ d)
    (hi : i≠0) (di : 3 ∣ i) (eq : d*U k i=3*t^2) : False := by
  obtain ⟨e,m,h,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi 3 (by decide)
  cases e with
  | zero => simp at di;contradiction
  | succ e =>
    have v := vm hk de ed h
    obtain ⟨a,va⟩ : ∃ a, V k m=2*a+1 := ⟨V k m/2,by omega⟩
    have aa : ¬2 ∣ a := by omega
    have c : a.Coprime d := by
      have dl : d ∣ V k m+1 := (show d ∣ k+1 by rw [←de];exact dvd_pow_self _ (by decide)).trans (off hk h).2
      have z := (Nat.gcd_dvd_right a d).trans dl
      rw [va,add_assoc] at z
      have s := (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a d) 2)).mp z
      rcases (Nat.dvd_prime Nat.prime_two).mp s with l|l
      · exact l
      have u := Nat.gcd_dvd_left a d
      rw [l] at u;contradiction
    have s : 3 ∣ V k m+1 := th.trans ((show d ∣ k+1 by rw [←de];exact dvd_pow_self _ (by decide)).trans (off hk h).2)
    have na : ¬3 ∣ a := by omega
    have al : a ∣ V k m-1 := by rw [va,Nat.add_sub_cancel];simp
    obtain ⟨w,u,b,_⟩ := peelThree hk al na e
    have g : a.Coprime (U k m) := by
      apply Nat.coprime_of_dvd
      intro p hp pa pu
      have one : (V k m:ZMod p)=1 := by rw [va,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff _ p).mpr pa];simp
      have y := congrArg (fun z : ℕ => (z:ZMod p)) (det hk m)
      push_cast at y
      rw [one,(ZMod.natCast_eq_zero_iff _ p).mpr pu] at y
      have z : (3:ZMod p)=0 := by linear_combination -y
      have l := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using z)
      rcases (Nat.dvd_prime Nat.prime_three).mp l with t|t
      · exact hp.ne_one t
      exact na (t ▸ pa)
    have f : a.Coprime (V k m+1) := by
      have j : V k m+1 ≡ 2 [MOD a] := by rw [va,add_assoc];simp [Nat.ModEq]
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,j,←Nat.gcd_rec]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr aa).symm
    rw [pow_succ,mul_assoc,u,show V k m-1=2*a by omega] at eq
    have cp := ((c.mul_right g).mul_right f).mul_right (b.mul_right (Nat.prime_two.coprime_iff_not_dvd.mpr aa).symm)
    rcases classify (t:=t) (by rw [←eq];ring) cp with ⟨x,hx⟩|⟨x,hx⟩
    · have := sqThree x;omega
    · omega

theorem vEight {i : ℕ} (hk : 3≤k) (de : d^2=k+1) (ed : 2 ∣ d) (hi : i≠0) (di : 3 ∣ i) :
    V k i%8=2 := by
  obtain ⟨m,rfl⟩ := di
  have p : V k m%8=2 ∨ V k m%4=3 := by
    by_cases dm : 3 ∣ m
    · exact .inl (vEight (i:=m) hk de ed (by omega) dm)
    exact .inr (vm hk de ed dm)
  have u := (triple hk m).2
  have b := congrArg (· % 8) u
  rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod] at b
  have a : V k m%8=2 ∨ V k m%8=3 ∨ V k m%8=7 := by omega
  rcases a with r|r|r <;> rw [r] at b <;> norm_num at b <;> omega
termination_by i

theorem even (hk : 3≤k) (de : d^2=k+1) (ed : 2 ∣ d) (hi : 1 < i)
    (eq : d*U k i=3*t^2) : False := by
  by_cases h : 3 ∣ i
  · by_cases dd : 3 ∣ d
    · exact threeCase hk de ed dd (by omega) h eq
    have dk : 3 ∣ k := by
      have s : d^2%3=1 := by rw [Nat.pow_mod];rcases (show d%3=1 ∨ d%3=2 by omega) with l|l <;> rw [l]
      omega
    have ei : 2 ∣ i := by
      by_contra ne
      have b := (Nat.prime_three.dvd_mul.mp (show 3 ∣ d*U k i by rw [eq];simp)).resolve_left dd
      exact (by decide : ¬3 ∣ 1) ((oddK (su hk) dk ne).mp b)
    obtain ⟨e,m,r,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : i≠0) 2 (by decide)
    cases e with
    | zero => simp at ei;contradiction
    | succ e =>
      have dm := (Nat.prime_three.dvd_mul.mp h).resolve_left (fun f => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow f))
      have v := vEight hk de ed (by omega) dm
      have g : 3 ∣ V k m := (oddK (sv hk) dk r).mpr dk
      obtain ⟨a,va⟩ : ∃ a, V k m=2*a := ⟨V k m/2,by omega⟩
      have aa : ¬2 ∣ a := by omega
      have al : a ∣ V k m := by rw [va];simp
      obtain ⟨w,u,b,_⟩ := peel hk al aa e
      have cp : a.Coprime d := by
        have l := (onV hk dm).of_dvd (show d ∣ k+1 by rw [←de];exact dvd_pow_self _ (by decide))
        have p : d.gcd (V k m)=d.gcd 2 := by rw [Nat.gcd_rec,l,←Nat.gcd_rec]
        have z := Nat.dvd_gcd (Nat.gcd_dvd_right a d) ((Nat.gcd_dvd_left _ _).trans al)
        rw [p] at z
        exact Nat.eq_one_of_dvd_one (by rw [←((Nat.prime_two.coprime_iff_not_dvd.mpr aa).symm.gcd_eq_one)];exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (z.trans (Nat.gcd_dvd_right _ _)))
      rw [pow_succ,mul_assoc,u,va] at eq
      have wv := (cp.mul_right (gcdUV hk al aa)).mul_right (b.mul_right (Nat.prime_two.coprime_iff_not_dvd.mpr aa).symm)
      have z : 3 ∣ a := by omega
      have e1 : a*(d*U k m*(w*2))=3*t^2 := by rw [←eq];ring
      obtain ⟨u,hu⟩ := z
      rw [hu,mul_assoc] at e1
      have f := Nat.eq_of_mul_eq_mul_left (by decide : 0<3) e1
      obtain ⟨y,hy⟩ := extract f (wv.of_dvd_left (show u ∣ a by rw [hu];simp))
      have := modSq y;omega
  exact cleanOff hk de ed h hi eq
end BitRace.Sq
