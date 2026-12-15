import BitRace.Replay.TowerScreen

/-! 两类正层命中都漏过全一数。允许任意合法起点，因而换起点重试也无效。 -/
namespace BitRace.Tower

variable {n s h b : ℕ}

def Offered (n h : ℕ) := ∃ x s : ℕ, 2≤x ∧ 0<s ∧
  ((Even x ∧ n=term 0 x s+1 ∧ h=2^(s+1)) ∨ (Odd x ∧ n=term 4 x s+2 ∧ h=2^(s+2)))

def modulus (n s : ℕ) := if mode n then 2^(s+2) else 2^(s+1)

theorem source (hn : 5<n) (pos : 0<s) (yes : hit n s=true) :
    Offered n (modulus n s) := by
  rcases identify hn yes with ⟨v,t⟩|⟨v,t⟩
  · exact ⟨2,s,by decide,pos,.inl ⟨by decide,t,by simp [modulus,v]⟩⟩
  · exact ⟨3,s,by decide,pos,.inr ⟨by decide,t,by simp [modulus,v]⟩⟩

theorem split_pair (a : Offered n h) :
    4 ∣ n-1 ∨ ∃ y : ℕ, 3≤y ∧ n+1=y*(y+2) := by
  obtain ⟨x,s,hx,pos,⟨ev,eq,_⟩|⟨_,eq,_⟩⟩ := a
  · exact .inl (dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ s+1)) (one_side ev eq).1)
  cases s with
  | zero => omega
  | succ s =>
    right
    have := high hx 4 s
    refine ⟨term 4 x s+1,by omega,?_⟩
    rw [eq,last,grow]
    ring

theorem ones (hb : 3≤b) : ¬Offered (2^b-1) h := by
  have up : 8≤2^b := Nat.pow_le_pow_right (by decide : 0<2) hb
  intro a
  rcases split_pair a with dvd|⟨y,hy,eq⟩
  · have : 4 ∣ 2^b := pow_dvd_pow 2 (by omega : 2≤b)
    omega
  rw [Nat.sub_add_cancel (by omega)] at eq
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show y ∣ 2^b from ⟨_,eq⟩)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show y+2 ∣ 2^b by rw [eq];exact dvd_mul_left _ _)
  have le : i≤j := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega)
  have d : y ∣ y+2 := by rw [hj,hi];exact pow_dvd_pow _ le
  have h₂ := Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_right (dvd_refl y)).mp d)
  omega

theorem ones_miss (hb : 3≤b) (pos : 0<s) : hit (2^b-1) s=false := by
  have up : 8≤2^b := Nat.pow_le_pow_right (by decide : 0<2) hb
  exact Bool.eq_false_iff.mpr (fun h => ones hb (source (by omega) pos h))

end BitRace.Tower
