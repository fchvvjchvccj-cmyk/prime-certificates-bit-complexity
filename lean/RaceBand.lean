import RaceBandFilter

/-! 先筛小系数，再用偶乘积恢复区间。H=1 时退化为旧的单判别式。 -/
namespace BitRace.PlusTrace.Band

variable {n F u H x y : ℕ}

def probe (n F u P : ℕ) : Bool :=
  let D := Nat.sqrt ((u-F*P + (F*P-u))^2+4*P)
  let l := F*((D+F*P-u)/2)+1
  let r := F*((D+u-F*P)/2)-1
  decide (1 < l ∧ 1 < r ∧ n = l*r)

def upper (F u H : ℕ) := (u+F*H)/(2*F)
def window (n F u H : ℕ) :=
  (List.range H).any fun i =>
    let P := 2*(upper F u H-i)
    (H == 1 || keep true n F P) && probe n F u P

theorem old (n F u : ℕ) : window n F u 1 = hit n F u := by
  simp [window,upper,hit,prodGuess,probe,List.range_succ]

theorem relation (hf : 4 ≤ F) (hn : n+1 = F*u) (hy : 0 < y)
    (eq : n = (F*x+1)*(F*y-1)) : u+x = F*(x*y)+y := by
  have h₀ : 4 ≤ F*y := hf.trans (Nat.le_mul_of_pos_right _ hy)
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < F)
  rw [mul_add,← hn,eq]
  have hs : F*y-1+1 = F*y := by omega
  nlinarith [congrArg (fun t => (F*x+1)*t) hs]

theorem narrow (hf : 4 ≤ F) (hh : 0 < H) (hu : u < (F*H)^2)
    (hx : H ≤ x) (hy : H ≤ y) (hm : u+x = F*(x*y)+y) :
    x < y+F*H ∧ y < x+F*H := by
  have ha : 4 ≤ F*H := hf.trans (Nat.le_mul_of_pos_right _ hh)
  constructor
  · by_contra! h
    have hp : F*H*(H+F*H)+x ≤ F*y*x+(H+F*H) := by
      have ht : H+F*H ≤ x := by omega
      nlinarith only [Nat.mul_le_mul_right x (Nat.mul_le_mul_left F hy),
        Nat.mul_le_mul_left (F*H-1) ht, Nat.sub_add_cancel (by omega : 1 ≤ F*H),
        show (F*H-1)*x+x=F*H*x by rw [Nat.sub_mul,one_mul];have := Nat.le_mul_of_pos_left x (by omega : 0<F*H);omega,
        show (F*H-1)*(H+F*H)+(H+F*H)=F*H*(H+F*H) by
          rw [Nat.sub_mul,one_mul];have := Nat.le_mul_of_pos_left (H+F*H) (by omega : 0<F*H);omega]
    nlinarith only [hp,hm,hu,hy,Nat.le_mul_of_pos_right (F*H) hh]
  · by_contra! h
    have ht : F*H*(F*H) ≤ F*x*y :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) (by omega)
    nlinarith

theorem locate (hf : 4 ≤ F) (he : Even F) (ho : Odd u)
    (hm : u+x = F*(x*y)+y) (hb : x < y+F*H ∧ y < x+F*H) :
    ∃ i < H, 2*(upper F u H-i) = x*y := by
  have ht : Even (x*y) := by
    obtain ⟨j,hj⟩ := he.mul_right (x*y)
    obtain ⟨k,hk⟩ := ho
    rcases Nat.even_or_odd x with h|h
    · exact h.mul_right _
    · obtain ⟨z,hz⟩ := h
      exact Even.mul_left (show Even y by rw [Nat.even_iff]; omega) _
  obtain ⟨k,hk⟩ := ht
  have h₁ : k*(2*F) = F*(x*y) := by rw [hk]; ring
  have lo : k ≤ upper F u H := (Nat.le_div_iff_mul_le (by omega : 0 < 2*F)).mpr (by omega)
  have hi : upper F u H < k+H := by
    unfold upper
    rw [Nat.div_lt_iff_lt_mul (by omega),add_mul,show H*(2*F) = 2*(F*H) by ring]
    omega
  exact ⟨upper F u H-k,by omega,by omega⟩

theorem found (hf : 4 ≤ F) (hx : 0 < x) (hy : 0 < y) (hm : u+x = F*(x*y)+y)
    (eq : n = (F*x+1)*(F*y-1)) : probe n F u (x*y) = true := by
  have h₀ : 4 ≤ F*y := hf.trans (Nat.le_mul_of_pos_right _ hy)
  have h₁ : 4 ≤ F*x := hf.trans (Nat.le_mul_of_pos_right _ hx)
  have hr : (u-F*(x*y)+(F*(x*y)-u))^2+4*(x*y) = (x+y)^2 := by
    rcases le_total x y with h|h
    · have hd : u-F*(x*y)+(F*(x*y)-u)+x=y := by omega
      nlinarith [congrArg (fun t : ℕ => t^2) hd]
    · have hd : u-F*(x*y)+(F*(x*y)-u)+y=x := by omega
      nlinarith [congrArg (fun t : ℕ => t^2) hd]
  simp only [probe,hr,Nat.sqrt_eq',decide_eq_true_eq]
  rw [show (x+y+F*(x*y)-u)/2=x by omega,show (x+y+u-F*(x*y))/2=y by omega]
  exact ⟨by omega,by omega,eq⟩

end BitRace.PlusTrace.Band
