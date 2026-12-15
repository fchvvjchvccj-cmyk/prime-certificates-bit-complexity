import TwinReduced

/-! 两端镜像、相邻读数和分段核验。 -/
namespace BitRace.TwinTrace
open BitRace.Hidden BitRace.Recover

theorem mirror {K : Type*} [Field K] {x v : K} (unit : x*v=1)
    {m S C : ℕ} (link : (m+1)*S=2*C) (good : D (x+v) C=0) :
    D (D (x+v) m) S = -D (x+v) S := by
  have u := (zeroTrace unit C).mp good
  have w := (zeroTrace (show v*x=1 by rw [mul_comm,unit]) C).mp (by rwa [add_comm])
  rw [← link,add_mul,one_mul,pow_add] at u w
  have e : x^S*v^S=1 := by rw [← mul_pow,unit,one_pow]
  rw [compose unit,traceD unit,traceD unit]
  have h : x^(m*S)= -v^S := by linear_combination v^S*u-x^(m*S)*e
  have g : v^(m*S)= -x^S := by linear_combination x^S*w-v^(m*S)*e
  rw [h,g]
  ring

theorem adjacent {n : ℕ} [NeZero n] (t : ZMod n) {m : ℕ} (h : 0 < m) :
    D t (2*m-1)=D t m*D t (m-1)-t ∧
    D t (2*m-1)=D t m*D t m*t-2*t-D t (2*m+1) := by
  have a := (congruences t 1 (m-1) m h).1
  rw [show 1+(m-1)+(m-1)=2*m-1 by omega,show 1+(m-1)=m by omega,D] at a
  have b := (congruences t (2*m-1) 1 m h).1
  rw [show 2*m-1+1=2*m by omega,D] at b
  have y := (congruences t 0 m m h).1
  rw [zero_add,← two_mul,D] at y
  constructor
  · linear_combination a
  · linear_combination b+t*y

theorem guardPrime {K : Type*} [Field K] {x v : K} {S e k r : ℕ}
    (unit : x*v=1) (so : Odd S)
    (ord : orderOf x=4*e) (ec : e ∣ S*r)
    (cop : Nat.Coprime (S*r) k) (nz : D (x+v) S≠0) :
    D (x+v) k ≠ 0 := by
  intro eq
  have d : orderOf x ∣ 4*k := orderOf_dvd_of_pow_eq_one (by
    rw [show 4*k=2*k*2 by ring,pow_mul,(zeroTrace unit k).mp eq]; ring)
  rw [ord] at d
  have ek := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (4:ℕ)) d
  have one := Nat.eq_one_of_dvd_one (show e ∣ 1 by
    rw [← cop.gcd_eq_one]; exact Nat.dvd_gcd ec ek)
  have neg : x^2 = -1 := by
    have pow := pow_orderOf_eq_one x
    rw [ord,one,mul_one,show 4=2*2 by decide,pow_mul] at pow
    rcases sq_eq_one_iff.mp pow with h|h
    · have bad := orderOf_dvd_of_pow_eq_one h
      rw [ord,one] at bad
      omega
    exact h
  apply nz
  rw [zeroTrace unit,pow_mul,neg,so.neg_one_pow]


theorem packet {α : Type*} (fs : List (α → α)) (x y : α)
    (cuts : List α) (len : cuts.length=fs.length)
    (test : (fs.zipWith (fun f z => f z) (x::cuts))=cuts)
    (last : (x::cuts).getLast?=some y) : fs.foldl (fun u f => f u) x=y := by
  induction fs generalizing x cuts with
  | nil =>
    have e : cuts=[] := List.length_eq_zero_iff.mp len
    subst cuts
    simpa using last
  | cons f fs ih =>
    cases cuts with
    | nil => simp at len
    | cons z zs =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.zipWith_cons_cons,List.cons.injEq] at test
      rw [List.foldl_cons,test.1]
      exact ih z zs len test.2 (by simpa using last)

end BitRace.TwinTrace
