import RaceSumExample

/-! 超出原门槛时，用下一个可行和对应的最小乘积。也排除平凡分解的平方根。 -/
namespace BitRace.OrbitEnd.Joint.SumGate
open PlusTrace Credit
variable {n F H M R u v t x y : ℕ}

theorem floorSum (hu : 0<u) (hv : 0<v) (hr : 1<R)
    (e : splitForm n M R u v) : (1+M)*(R+M*(u+v-1))≤n := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨r,he⟩ := Nat.exists_eq_add_of_le hr.le
  rw [e,ha,hb,he,show 1+a+(1+b)-1=1+a+b by omega]
  linarith only [Nat.zero_le (M*a*(r+M*b))]

theorem sharp (d : Data n F H R) (ht' : t≤F+1)
    (res : n/(F*H) ≡ t [MOD F])
    (cut : n<(1+F*H)*(R+F*H*(t+F-1)))
    (no : ∀ z : ℕ, (1+R+F*H*t)^2=4*n+z^2 → n+1≤1+R+F*H*t) : n.Prime := by
  by_contra bad
  obtain ⟨u,v,hu,hv,e⟩ := coords d bad
  have b := floorSum hu hv d.one e
  have lt : u+v<t+F := by
    by_contra! h
    apply cut.not_ge
    exact le_trans (by gcongr) b
  have m : u+v ≡ t [MOD F] := (equations d e).2.1.symm.trans res
  have eq : u+v=t := by
    rcases le_total (u+v) t with l|l
    · by_contra ne
      have := Nat.le_of_dvd (show 0<t-(u+v) by omega) ((Nat.modEq_iff_dvd' l).mp m)
      omega
    · by_contra ne
      have := Nat.le_of_dvd (show 0<u+v-t by omega) ((Nat.modEq_iff_dvd' l).mp m.symm)
      omega
  obtain ⟨z,hz⟩ := discriminant e
  rw [eq] at hz
  have hh := no z hz
  have hr := d.one
  have hm := d.small
  have hM : 0<F*H := by omega
  have h₁ : 0<F*H*u := by positivity
  rw [←eq,e] at hh
  nlinarith only [hh,Nat.mul_lt_mul_of_pos_left (show 1<R+F*H*v by omega) h₁]

theorem threeProducts {K : Type} [CommRing K] (z : K) :
    norm z = (let b := z*z; let c := b*z; c*(c-b+3*z)+5*b-2*z+1) := by
  unfold norm;dsimp;ring

theorem nine :
    (18200:ZMod 39367)^3≠1 ∧ ((18200:ZMod 39367)^3)^3=1 ∧
    cubic (17267:ZMod 39367)=0 ∧
    recover (39367/63) 9=3 ∧ (1+55+63*3)^2<4*39367 := by decide +kernel

theorem examples :
    (1651=13*127 ∧ norm (77:ZMod 1651)=0 ∧ 1651<4*21^2 ∧
      (1+13+21*recover (1651/21) 3)^2<4*1651) ∧
    (13201=43*307 ∧ norm (125:ZMod 13201)=0 ∧ ¬13 ∣ 13201 ∧
      13201=(1+42)*(13+42*(2+6-1)) ∧ (1+13+42*recover (13201/42) 6)^2<4*13201) ∧
    (Nat.Prime 97 ∧ norm (2:ZMod 97)=0 ∧ ¬13 ∣ 97 ∧
      (1+13+21*recover (97/21) 3)^2=4*97+96^2) := by decide +kernel

end BitRace.OrbitEnd.Joint.SumGate
