import RaceInlineLink

/-! 当 F 的不同素因子为二和三时，以一个六次分圆等式代替顶层幂与两个降阶非零条件。
    充分性必须对合数成立，必要性只在已通过可靠验证的输入上使用。 -/
namespace BitRace.OrbitEnd.Inline
open Joint PlusTrace Credit

variable {n : ℕ} {w : Cert}

def sixth (z : ZMod n) := z^2-z+1

theorem forceSix {z : ZMod n} (cp : Nat.Coprime 6 n) (h : sixth z=0) :
    z^6=1 ∧ IsUnit (z^3-1) ∧ IsUnit (z^2-1) := by
  have h₂ : IsUnit (2:ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr (cp.of_dvd_left (by decide))
  have h₃ : IsUnit (3:ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 3 n).mpr (cp.of_dvd_left (by decide))
  unfold sixth at h
  have a : z^3 = -1 := by linear_combination (z+1)*h
  refine ⟨by rw [show 6=3*2 by decide,pow_mul,a];ring,?_,?_⟩
  · rw [a,show (-1:ZMod n)-1= -2 by ring];exact h₂.neg
  · apply isUnit_of_dvd_unit _ h₃
    refine ⟨-z-1,?_⟩
    linear_combination (z+2)*h

theorem needSix [Fact n.Prime] {z : ZMod n} (top : z^6=1)
    (a : z^3-1≠0) (b : z^2-1≠0) : sixth z=0 := by
  have h : (z^3-1)*(z^3+1)=0 := by linear_combination top
  have h' : z^3+1=0 := (mul_eq_zero.mp h).resolve_left a
  have e : (z+1)*sixth z=0 := by unfold sixth;linear_combination h'
  exact (mul_eq_zero.mp e).resolve_left fun bad => b (by linear_combination (z-1)*bad)

def base (w : Cert) (n : ℕ) := (w.x:ZMod n)^(w.F/6)
def positive (w : Cert) (n : ℕ) := (w.L.dedup.map (delta n w.H w.a)).prod

theorem powerParts (w : Cert) (n : ℕ) (h : 6 ∣ w.F) (ls : w.U.dedup=[2,3]) :
    (w.x:ZMod n)^w.F=(base w n)^6 ∧
    mask n w.F w.x w.H w.a w.U w.L =
      ((base w n)^3-1)*((base w n)^2-1)*positive w n := by
  have hd := Nat.div_mul_cancel h
  have ha : w.F/2=w.F/6*3 := by omega
  have hb : w.F/3=w.F/6*2 := by omega
  simp only [mask,ls,minus,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    base,positive,ha,hb,←pow_mul,hd,and_self]

def fast (w : Cert) (n : ℕ) :=
  w.layout n && decide (n.size≤total w.book ∧ sixth (base w n)=0 ∧
    (pair (w.a:ZMod n) w.H).1=2 ∧ positive w n≠0)

theorem fastEq (w : Cert) (n : ℕ) (h : 6 ∣ w.F) (ls : w.U.dedup=[2,3]) :
    fast w n=run w n := by
  by_cases ok : w.layout n=true
  · obtain ⟨e,t⟩ := powerParts w n h ls
    have l := ok
    rw [Cert.layout,decide_eq_true_eq] at l
    have cp : Nat.Coprime 6 n := ((Nat.coprime_self_sub_left (by have := l.1;omega : 1≤n)).mpr
      (Nat.coprime_one_left n)).of_dvd_left (h.trans l.2.2.2.1)
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro yes
      rw [fast,ok,Bool.true_and,decide_eq_true_eq] at yes
      obtain ⟨s,b,eq,v⟩ := yes
      obtain ⟨top,u,j⟩ := forceSix cp b
      rw [finalCheck ⟨ok,s,e.trans top,eq⟩,decide_eq_true_eq,t]
      exact fun hz => v ((u.mul j).mul_left_cancel (hz.trans (mul_zero _).symm))
    · intro yes
      let : Fact n.Prime := ⟨sound yes⟩
      simp only [run,check,prepared,ok,result ok,Bool.true_and,Bool.and_eq_true,
        decide_eq_true_eq,e,t] at yes
      obtain ⟨⟨top,eq,ne⟩,s⟩ := yes
      have q := left_ne_zero_of_mul ne
      rw [fast,ok,Bool.true_and,decide_eq_true_eq]
      exact ⟨s,needSix top (left_ne_zero_of_mul q) (right_ne_zero_of_mul q),eq,right_ne_zero_of_mul ne⟩
  · simp [fast,run,check,prepared,ok]

end BitRace.OrbitEnd.Inline
