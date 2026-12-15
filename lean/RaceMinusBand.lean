import RaceBandSieve

/-! 前驱分支，两个因子均为 1 模 F。和与积共同决定候选。 -/
namespace BitRace.PlusTrace.Band.Minus
variable {n F u H x y : ℕ}

def probe (n F u P : ℕ) : Bool :=
  let S := u-F*P
  let D := Nat.sqrt (S^2-4*P)
  let l := F*((S+D)/2)+1
  let r := F*((S-D)/2)+1
  decide (1 < l ∧ 1 < r ∧ n = l*r)

def sieve (n F u H : ℕ) : Bool :=
  ((List.range (H-1)).any fun i => proper n (F*(i+1)+1)) ||
  ((List.range H).any fun i =>
    let P := 2*(u/(2*F)-i)
    keep false n F P && probe n F u P)

theorem clear (hp : n.Prime) : sieve n F u H = false := by
  have h (d : ℕ) : proper n d = false := by
    simp only [proper,decide_eq_false_iff_not]
    rintro ⟨hl,hr,hd⟩
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  have hp' (P : ℕ) : probe n F u P = false := by
    simp only [probe,decide_eq_false_iff_not]
    exact fun ⟨hl,hr,he⟩ => composite hl hr he hp
  simp [sieve,h,hp']

theorem locate (hf : 0 < F) (hh : 0 < H) (he : Even F) (ho : Odd u)
    (hu : u < (F*H)^2) (hx : H ≤ x) (hy : H ≤ y) (hm : u = F*(x*y)+x+y) :
    ∃ i < H, 2*(u/(2*F)-i) = x*y := by
  have ht : Even (x*y) := by
    obtain ⟨j,hj⟩ := he.mul_right (x*y)
    obtain ⟨k,hk⟩ := ho
    rcases Nat.even_or_odd x with h|h
    · exact h.mul_right _
    · obtain ⟨z,hz⟩ := h
      exact Even.mul_left (show Even y by rw [Nat.even_iff]; omega) _
  obtain ⟨k,hk⟩ := ht
  have bound : x*y < F*H*H := by
    apply Nat.lt_of_mul_lt_mul_left (a := F)
    nlinarith
  have hs : x+y < 2*F*H := by
    apply Nat.lt_of_mul_lt_mul_right (a := H)
    nlinarith [Nat.mul_le_mul_left x hy,Nat.mul_le_mul_right y hx]
  have h₁ : k*(2*F) = F*(x*y) := by rw [hk]; ring
  have lo : k ≤ u/(2*F) := (Nat.le_div_iff_mul_le (by omega : 0 < 2*F)).mpr (by omega)
  have hi : u/(2*F) < k+H := by
    rw [Nat.div_lt_iff_lt_mul (by omega),add_mul,show H*(2*F) = 2*F*H by ring]
    omega
  exact ⟨u/(2*F)-k,by omega,by omega⟩

theorem found (hf : 0 < F) (hx : 0 < x) (hy : 0 < y) (hm : u = F*(x*y)+x+y)
    (eq : n = (F*x+1)*(F*y+1)) : probe n F u (x*y) = true := by
  have h₀ : 0 < F*y := by positivity
  have h₁ : 0 < F*x := by positivity
  have hr : u-F*(x*y) = x+y := by omega
  simp only [probe,hr,decide_eq_true_eq]
  rcases le_total x y with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (x+(x+d))^2-4*(x*(x+d)) = d^2 by
          apply Nat.sub_eq_of_eq_add;ring,Nat.sqrt_eq',
        show (x+(x+d)+d)/2=x+d by omega,show (x+(x+d)-d)/2=x by omega]
    exact ⟨by omega,by omega,by rw [eq,mul_comm]⟩
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (y+d+y)^2-4*((y+d)*y) = d^2 by
          apply Nat.sub_eq_of_eq_add;ring,Nat.sqrt_eq',
        show (y+d+y+d)/2=y+d by omega,show (y+d+y-d)/2=y by omega]
    exact ⟨by omega,by omega,eq⟩

theorem caught (hf : 0 < F) (hh : 0 < H) (he : Even F) (ho : Odd u)
    (hu : u < (F*H)^2) (hn : n = F*u+1)
    (hx : 0 < x) (hy : 0 < y) (eq : n = (F*x+1)*(F*y+1)) :
    sieve n F u H = true := by
  have hl : 1 < F*x+1 := by have : 0 < F*x := Nat.mul_pos hf (by assumption); omega
  have hr : 1 < F*y+1 := by have : 0 < F*y := Nat.mul_pos hf (by assumption); omega
  rw [sieve,Bool.or_eq_true]
  by_cases ax : x < H
  · left
    have ht : F*x+1 < n := eq.symm ▸ lt_mul_of_one_lt_right (by omega) hr
    have hd : F*x+1 ∣ n := ⟨_,eq⟩
    apply List.any_eq_true.mpr
    exact ⟨x-1,List.mem_range.mpr (by omega),by simp [proper,Nat.sub_add_cancel hx,hl,ht,hd]⟩
  by_cases ay : y < H
  · left
    have ht : F*y+1 < n := eq.symm ▸ lt_mul_of_one_lt_left (by omega) hl
    have hd : F*y+1 ∣ n := by rw [eq];exact dvd_mul_left _ _
    apply List.any_eq_true.mpr
    exact ⟨y-1,List.mem_range.mpr (by omega),by simp [proper,Nat.sub_add_cancel hy,hr,ht,hd]⟩
  right
  have hm : u = F*(x*y)+x+y := by
    apply Nat.eq_of_mul_eq_mul_left hf
    nlinarith
  obtain ⟨i,hi,hi'⟩ := locate hf hh he ho hu (by omega) (by omega) hm
  apply List.any_eq_true.mpr
  exact ⟨i,List.mem_range.mpr hi,by
    rw [hi',Bool.and_eq_true]
    exact ⟨keepMinus eq,found hf hx hy hm eq⟩⟩

end BitRace.PlusTrace.Band.Minus
