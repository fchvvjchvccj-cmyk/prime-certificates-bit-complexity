import RaceLiftBarrier

/-! 前驱给出模 G 余一，后继给出模 F 的正负一。
    按 G 跳过小系数和判别式窗口里的不可能项。 -/
namespace BitRace.PlusTrace.Cross
open Band

variable {n F G u H x y : ℕ}

def start (F G u H : ℕ) := (u+F*(G*H))/(2*(F*G))

def smallGrid (n F G u H : ℕ) : Bool :=
  ((List.range (H-1)).any fun i => proper n (F*(G*(i+1))+1)) ||
  ((List.range H).any fun i => proper n (F*(u%G+G*i)-1))

def windowGrid (n F G u H : ℕ) : Bool :=
  (List.range H).any fun i =>
    let P := 2*G*(start F G u H-i)
    keep true n F P && probe n F u P

def screen (n F G u H : ℕ) := smallGrid n F G u H || windowGrid n F G u H

theorem clear (hp : n.Prime) : screen n F G u H = false := by
  have h (d : ℕ) : proper n d = false := by
    simp only [proper,decide_eq_false_iff_not]
    rintro ⟨hl,hr,hd⟩
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  have ht (P : ℕ) : probe n F u P = false := by
    simp only [probe,decide_eq_false_iff_not]
    exact fun ⟨hl,hr,he⟩ => composite hl hr he hp
  simp [screen,smallGrid,h,windowGrid,ht]

theorem residue (hg : G ∣ x) (hm : u+x=F*(x*y)+y) : u%G=y%G := by
  have ha : G ∣ F*(x*y) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hg _) _
  have he := congrArg (fun v => v%G) hm
  simpa only [Nat.add_mod u x,Nat.add_mod (F*(x*y)) y,Nat.mod_eq_zero_of_dvd hg,
    Nat.mod_eq_zero_of_dvd ha,add_zero,zero_add,Nat.mod_mod] using he

theorem atIndex (hf : 4 ≤ F) (he : Even F) (ho : Odd u)
    (hg : Odd G) (hx : G ∣ x*y) (hm : u+x=F*(x*y)+y)
    (hb : x < y+F*(G*H) ∧ y < x+F*(G*H)) :
    ∃ i < H, 2*G*(start F G u H-i)=x*y := by
  obtain ⟨_,_,h⟩ := locate hf he ho hm hb
  have h₂ : 2 ∣ x*y := by rw [← h];exact dvd_mul_right _ _
  have hp : 0 < G := by obtain ⟨a,ha⟩ := hg;omega
  obtain ⟨k,hk⟩ := (Nat.coprime_two_right.mpr hg).symm.mul_dvd_of_dvd_of_dvd h₂ hx
  have ht : k*(2*(F*G))=F*(x*y) := by rw [hk];ring
  have hfg : 0 < 2*(F*G) := by positivity
  have hlo : k ≤ start F G u H := (Nat.le_div_iff_mul_le hfg).mpr (by omega)
  have hhi : start F G u H < k+H := by
    rw [start,Nat.div_lt_iff_lt_mul hfg,add_mul,show H*(2*(F*G))=2*(F*(G*H)) by ring]
    omega
  refine ⟨start F G u H-k,by omega,?_⟩
  rw [show start F G u H-(start F G u H-k)=k by omega,hk]

theorem caught (hf : 4 ≤ F) (he : Even F) (ho : Odd u) (hg : Odd G)
    (hh : 0 < H) (hu : u < (F*(G*H))^2) (hn : n+1 = F*u)
    (hx : 0 < x) (hy : 0 < y) (eq : n = (F*x+1)*(F*y-1)) (hd : G ∣ x) :
    screen n F G u H = true := by
  have hl : 1 < F*x+1 := by have := Nat.le_mul_of_pos_right F hx;omega
  have hr : 1 < F*y-1 := by have := Nat.le_mul_of_pos_right F hy;omega
  have hp : 0 < G := by obtain ⟨a,ha⟩ := hg;omega
  have hm := relation hf hn hy eq
  rw [screen,Bool.or_eq_true]
  by_cases ax : x < G*H
  · left
    rw [smallGrid,Bool.or_eq_true]
    left
    have ht : F*x+1 < n := eq.symm ▸ lt_mul_of_one_lt_right (by omega) hr
    have hdiv : F*x+1 ∣ n := ⟨_,eq⟩
    obtain ⟨a,ha⟩ := hd
    have ha₁ : 0 < a := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at ha;omega
    have ha₂ : a < H := Nat.lt_of_mul_lt_mul_left (by rwa [← ha] : G*a < G*H)
    apply List.any_eq_true.mpr
    exact ⟨a-1,List.mem_range.mpr (by omega),by simp [proper,Nat.sub_add_cancel ha₁,← ha,hl,ht,hdiv]⟩
  by_cases ay : y < G*H
  · left
    rw [smallGrid,Bool.or_eq_true]
    right
    have ht : F*y-1 < n := eq.symm ▸ lt_mul_of_one_lt_left (by omega) hl
    have hdiv : F*y-1 ∣ n := by rw [eq];exact dvd_mul_left _ _
    have hq : y/G < H := by rw [Nat.div_lt_iff_lt_mul hp,mul_comm H];exact ay
    apply List.any_eq_true.mpr
    refine ⟨y/G,List.mem_range.mpr hq,?_⟩
    simp [proper,residue hd hm,Nat.mod_add_div,hr,ht,hdiv]
  right
  obtain ⟨i,hi,hi'⟩ := atIndex hf he ho hg (dvd_mul_of_dvd_left hd y) hm (narrow hf (Nat.mul_pos hp hh) hu
    (by omega) (by omega) hm)
  apply List.any_eq_true.mpr
  exact ⟨i,List.mem_range.mpr hi,by
    rw [hi',Bool.and_eq_true]
    exact ⟨keepPlus (by omega) eq,found hf hx hy hm eq⟩⟩

end BitRace.PlusTrace.Cross
