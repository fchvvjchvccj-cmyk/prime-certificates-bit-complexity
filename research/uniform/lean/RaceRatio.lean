import tools.e3.FoldSeven
import RecoverMean
import RaceClaspLocal

/-! 规约到同一个素因子，普通标量门与负号门共用大小界。 -/
namespace BitRace.Ratio
open BitRace.Fold
variable {n p q j s : ℕ}

theorem size (hp : p≤q) (hj : 1≤j) (eq : n=1+j*p*q) (hq : 1<q) :
    n<(j*q+1)^2 := by
  have t : p≤j*q := hp.trans (by nlinarith)
  have m := Nat.mul_le_mul_left (j*q) t
  have pos : 0<j*q := by positivity
  nlinarith

theorem simple (pq : q.Prime) (oq : Odd q) (pn : 1<n)
    (sub : 2*q ∣ n-1) (small : n<(2*q+1)^2)
    (w : ZMod n) (top : w^q=1) (diff : w≠1) : n.Prime := by
  have co : q.Coprime n := by
    have dv := (dvd_mul_left q 2).trans sub
    obtain ⟨k,hk⟩ := dv
    rw [show n=1+q*k by omega]
    exact ((Nat.coprime_add_mul_left_left _ _ _).mpr (by simp)).symm
  obtain ⟨r,pr,dv,ne⟩ := visible pn pq.pos co top diff
  let : Fact r.Prime := ⟨pr⟩
  let y := ZMod.castHom dv (ZMod r) w
  have ty : y^q=1 := by unfold y;rw [←map_pow,top,map_one]
  have yy : y≠0 := by intro h;rw [h,zero_pow pq.ne_zero] at ty;exact zero_ne_one ty
  have ord : orderOf y=q := by
    rcases pq.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one ty) with h|h
    · have a := pow_orderOf_eq_one y
      rw [h,pow_one] at a
      exact (ne a).elim
    exact h
  have rd : q ∣ r-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one yy
  have ev : 2 ∣ r-1 := by
    have e := pr.eq_two_or_odd
    rcases e with h|h
    · rw [h] at rd;norm_num at rd
      exact (pq.ne_one rd).elim
    · omega
  have full := (Nat.coprime_two_left.mpr oq).mul_dvd_of_dvd_of_dvd ev rd
  by_contra bad
  obtain ⟨r,s,rp,rs,fac⟩ := product pn pr dv bad full sub
  apply (not_le.mpr small)
  rw [fac,pow_two,add_comm (2*q)]
  exact Nat.mul_le_mul (Nat.add_le_add_left (le_mul_of_one_le_right (Nat.zero_le _) rp) _)
    (Nat.add_le_add_left (le_mul_of_one_le_right (Nat.zero_le _) (rp.trans rs)) _)

theorem scalar (pq : q.Prime) (oq : Odd q) (hp : 0<p) (le : p≤q)
    (eq : n=1+2*p*q) (w : ZMod n) (top : w^q=1) (diff : w≠1) : n.Prime := by
  have pp := pq.pos
  exact simple pq oq (by rw [eq];have : 0<2*p*q := (by positivity);omega)
    (by rw [eq,Nat.add_sub_cancel_left];exact ⟨p,by ring⟩)
    (size le (by decide) eq pq.one_lt) w top diff

theorem signed (pq : q.Prime) (oq : Odd q) (hp : 0<p) (le : p≤q)
    (hj : 1<2^j) (eq : n=1+2^j*p*q) (x : ZMod n)
    (test : (x^(2^j/2))^q= -1) (dif : x^(2^j/2)≠ -1) : n.Prime := by
  have pp := pq.pos
  have big : 1<n := by rw [eq];have : 0<2^j*p*q := (by positivity);omega
  apply seven pq oq hj big (by rw [eq,mul_right_comm]) (size le hj.le eq pq.one_lt) x
  · rwa [pow_right_comm]
  intro h
  have ev : 2 ∣ 2^j := dvd_pow_self _ (by intro k;rw [k,pow_zero] at hj;omega)
  have z : (x^(2^j/2))^2=1 := by rw [←pow_mul,Nat.div_mul_cancel ev,h]
  apply dif
  rw [←test]
  obtain ⟨a,ha⟩ := oq
  rw [ha,pow_succ,pow_mul,z,one_pow,one_mul]

theorem weakenNorm (big : 1<n) (dv : s ∣ n-1) (pos : 0<s) (odd : Odd s)
    (x : ZMod n) (top : x^s= -1) (diff : x≠ -1) :
    ∃ r : ℕ, r.Prime ∧ ∃ dr : r ∣ n, ZMod.castHom dr (ZMod r) x ≠ -1 := by
  obtain ⟨k,hk⟩ := dv
  have co : s.Coprime n := by
    rw [show n=1+s*k by omega]
    exact ((Nat.coprime_add_mul_left_left _ _ _).mpr (by simp)).symm
  obtain ⟨r,pr,d,h⟩ := visible big pos co
    (show (-x)^s=1 by rw [odd.neg_pow,top,neg_neg]) (by intro e;exact diff (neg_eq_iff_eq_neg.mp e))
  exact ⟨r,pr,d,fun a => h (by rw [map_neg,a,neg_neg])⟩

end BitRace.Ratio
