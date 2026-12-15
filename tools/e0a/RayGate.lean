import RayRoot
/-! 两套终点只在素数端要求根集穷尽。 -/
namespace BitRace.Ray
variable {R : Type*} [CommRing R]

def four (t h v : R) : Prop :=
  let p := t*(h^2+1)
  let s := t*(2*h^3-h)
  v=p ∨ v= -p ∨ v=s ∨ v= -s

theorem pair {t h : R} (e : h^4+1=h^2) (b : h=3*t^2) :
    (t*(h^2+1))^2=h^3 ∧ (t*(2*h^3-h))^2= -h^3 := by
  obtain ⟨c,_,_,d,_,u⟩ := sparse e b
  have a := square e b
  constructor
  · rw [show t*(h^2+1)= -(root t h)^3 by rw [c];ring, neg_sq,←pow_mul,
      mul_comm 3 2,pow_mul,a]
  · rw [show t*(2*h^3-h)= -(root t h)^9 by rw [d];ring,neg_sq,←pow_mul,
      show 9*2=12+2*3 by decide,pow_add,u,pow_mul,a];ring

theorem accept {t h v : R} (e : h^4+1=h^2) (b : h=3*t^2)
    (f : four t h v) : v^4= -1 := by
  have a : h^6= -1 := by linear_combination (h^2+1)*e
  obtain ⟨c,d⟩ := pair e b
  rw [show v^4=(v^2)^2 by ring]
  rcases f with rfl|rfl|rfl|rfl <;> simp only [neg_sq,c,d,←pow_mul] <;> exact a

theorem cover [IsDomain R] {t h v : R} (e : h^4+1=h^2) (b : h=3*t^2)
    (f : v^4= -1) : four t h v := by
  have a : h^6= -1 := by linear_combination (h^2+1)*e
  obtain ⟨c,d⟩ := pair e b
  have p : (v^2-(t*(h^2+1))^2)*(v^2-(t*(2*h^3-h))^2)=0 := by
    rw [c,d];linear_combination f-a
  simpa only [four,or_assoc,mul_eq_zero,sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg] using p

theorem odd {t h : R} (e : h^4+1=h^2) (b : h=3*t^2) (i : ℕ) :
    (root t h^(2*i+1))^12= -1 := by
  rw [←pow_mul,mul_comm _ 12,pow_mul,(sparse e b).2.2.2.2.2,pow_succ,pow_mul]
  simp

theorem bridge (x : R) (m : ℕ) : (x^(2*4^m))^12=(x^(4^(m+1)))^6 := by
  rw [←pow_mul,←pow_mul,pow_succ];congr 1;ring

variable {n H m : ℕ}

theorem twelve (h : H=3*4^(m+2)) (shape : n+H^2=H^4+1) (x : ZMod n)
    (hit : (x^(2*4^m))^12= -1) : n.Prime :=
  Plus.sound h shape x ((bridge x m).symm.trans hit)

theorem sound (h : H=3*4^(m+2)) (shape : n+H^2=H^4+1) (x : ZMod n)
    (hit : four (2^(m+2)) (H:ZMod n) (x^(2*4^m))) : n.Prime := by
  have e := congrArg (fun j : ℕ => (j:ZMod n)) shape
  push_cast at e
  simp only [ZMod.natCast_self,zero_add] at e
  have b : (H:ZMod n)=3*(2^(m+2))^2 := by
    rw [h];push_cast;rw [←pow_mul,mul_comm (m+2),pow_mul];norm_num
  have a := accept e.symm b hit
  apply twelve h shape x
  rw [show 12=4*3 by decide,pow_mul,a];norm_num

theorem generate (h : H=3*4^(m+2)) (shape : n+H^2=H^4+1) (p : n.Prime) :
    four (2^(m+2)) (H:ZMod n) ((((5:ZMod n)^(H^3-H))^3)^(2*4^m)) := by
  have : Fact n.Prime := ⟨p⟩
  have e := congrArg (fun j : ℕ => (j:ZMod n)) shape
  push_cast at e
  simp only [ZMod.natCast_self,zero_add] at e
  apply cover e.symm
  · rw [h];push_cast;rw [←pow_mul,mul_comm (m+2),pow_mul];norm_num
  rw [←pow_mul,←pow_mul,show 3*(2*4^m*4)=2*4^m*12 by ring,pow_mul,bridge]
  exact Plus.generate h shape p
end BitRace.Ray
