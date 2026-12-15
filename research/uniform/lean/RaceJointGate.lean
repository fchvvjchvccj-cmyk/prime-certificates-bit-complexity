import RaceJointCRT

/-! 不必形成最后的乘积。首行保留时按 F、H、R 的位长计分，
    排除首行后可利用奇性使两侧的步长都翻倍。 -/
namespace BitRace.OrbitEnd.Joint
open Credit PlusTrace

variable {n F H R p q j x a : ℕ}

theorem oddPrime (odd : n%2=1) (hp : p.Prime) (dv : p ∣ n) : 2<p := by
  have := hp.two_le
  by_contra! le
  have hz : 2 ∣ n := (show p=2 by omega) ▸ dv
  omega

theorem evenStep (odd : n%2=1) (base : Aligned n F H) (cp : Nat.Coprime 2 F) :
    Aligned n (2*F) H := by
  obtain ⟨big,d,p,hp,dv,df,hs⟩ := base
  have ne : ¬ 2 ∣ p := fun h => by have := h.trans dv;omega
  exact ⟨by omega,cp.mul_dvd_of_dvd_of_dvd (by omega) d,p,hp,dv,
    cp.mul_dvd_of_dvd_of_dvd (by omega) df,hs⟩

def ledger (F H R : ℕ) (drop : Bool) : List Packet :=
  if drop then [seed F,seed H,seed 2] else [⟨F,false⟩,⟨H,false⟩,⟨R,false⟩]

def Ready (n F H R : ℕ) (drop : Bool) :=
  2≤n ∧ n%2=1 ∧ Aligned n F H ∧ 1<H ∧ H ∣ n+1 ∧ F.Coprime H ∧
  1<R ∧ H ∣ R+1 ∧
  (if drop then Nat.Coprime 2 F ∧ Nat.Coprime 2 H ∧ R<2*F*H ∧ 2*F ∣ R-1 ∧ ¬R ∣ n
   else R<F*H ∧ F ∣ R-1)

theorem ledgerBound {drop : Bool} (v : Ready n F H R drop) (bad : ¬n.Prime) :
    2^total (ledger F H R drop)≤n := by
  obtain ⟨two,odd,base,big,dv,cp,r,hv,extra⟩ := v
  have f := base.1
  cases drop with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at extra
    have l := lower (k:=0) two base dv cp r extra.1 extra.2 hv rfl bad
    simp only [zero_mul,add_zero] at l
    change 2^(Packet.points ⟨F,false⟩+(Packet.points ⟨H,false⟩+(Packet.points ⟨R,false⟩+0)))≤n
    rw [add_zero,pow_add,pow_add]
    have b := Nat.mul_le_mul (Packet.lower (a:=⟨F,false⟩) (by exact Nat.zero_lt_of_lt f))
      (Nat.mul_le_mul (Packet.lower (a:=⟨H,false⟩) (by exact Nat.zero_lt_of_lt big))
        (Packet.lower (a:=⟨R,false⟩) (by exact Nat.zero_lt_of_lt r)))
    change _ ≤ F*(H*R) at b
    rw [←mul_assoc F H R] at b
    exact b.trans ((Nat.mul_le_mul_right R (Nat.le_succ _)).trans l)
  | true =>
    simp only [ite_true] at extra
    obtain ⟨c,d,u,w,no⟩ := extra
    have l := lower (k:=1) two (evenStep odd base c) dv (d.mul_left cp) r u w hv
      (by simp [skip,no]) bad
    change 2^((seed F).points+((seed H).points+((seed 2).points+0)))≤n
    rw [add_zero,pow_add,pow_add]
    have b := Nat.mul_le_mul (Packet.lower (a:=seed F) (by exact Nat.zero_lt_of_lt f))
      (Nat.mul_le_mul (Packet.lower (a:=seed H) (by exact Nat.zero_lt_of_lt big))
        (Packet.lower (a:=seed 2) (by decide)))
    change _ ≤ F^2*(H^2*2^2) at b
    rw [show F^2*(H^2*2^2)=(2*F*H)*(2*F*H) by ring] at b
    exact b.trans ((Nat.mul_le_mul (Nat.le_succ _) (by omega)).trans l)

theorem sufficient {drop : Bool} (v : Ready n F H R drop)
    (score : n.size≤total (ledger F H R drop)) : n.Prime := by
  by_contra bad
  exact (Nat.lt_size_self n).not_ge
    ((Nat.pow_le_pow_right (by decide) score).trans (ledgerBound v bad))

def checkBase (n q j x H R : ℕ) (drop : Bool) :=
  let F := q^(j+1)
  decide (2≤n ∧ n%2=1 ∧ q.Prime ∧ F ∣ n-1 ∧ (x:ZMod n)^(q^j)≠1 ∧
    ((x:ZMod n)^(q^j))^q=1 ∧ 1<H ∧ H ∣ n+1 ∧ F.Coprime H ∧ 1<R ∧ H ∣ R+1 ∧
    (if drop then Nat.Coprime 2 F ∧ Nat.Coprime 2 H ∧ R<2*F*H ∧ 2*F ∣ R-1 ∧ ¬R ∣ n
     else R<F*H ∧ F ∣ R-1))

variable {drop : Bool}

theorem ready (ok : checkBase n q j x H R drop=true) (s : Signs n H) :
    Ready n (q^(j+1)) H R drop := by
  simp only [checkBase,decide_eq_true_eq] at ok
  obtain ⟨t,o,hq,d,hx,he,h,dh,cp,r,v,w⟩ := ok
  exact ⟨t,o,align (root t hq d _ hx he) s,h,dh,cp,r,v,w⟩

def single (n q j x H a R : ℕ) (drop : Bool) :=
  checkBase n q j x H R drop && decide (H.Prime ∧ 2<a ∧ (a-2).Coprime n ∧
    (pair (a:ZMod n) H).1=2 ∧ n.size≤total (ledger (q^(j+1)) H R drop))

theorem singleSound (ok : single n q j x H a R drop=true) : n.Prime := by
  rw [single,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨base,hh,ha,cp,eq,score⟩ := ok
  refine sufficient (ready base ?_) score
  simp only [checkBase,decide_eq_true_eq] at base
  exact fun _ hp dv => sign hp (oddPrime base.2.1 hp dv) dv hh (a:=a) ⟨ha,cp,eq⟩

end BitRace.OrbitEnd.Joint
