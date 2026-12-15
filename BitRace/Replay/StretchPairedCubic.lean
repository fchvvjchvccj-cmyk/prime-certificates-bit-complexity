import BitRace.Replay.StretchPairedInterval
import Mathlib.Tactic.Linarith

/-!
A terminal for the single residue class one. After the common prime
in EF63, only two quadratic equations and one possible cubic equation
remain when T cubed is at most A to the fourth. The signed remainder
of Q R modulo A is represented by E minus F. Nonnegative balances
keep all identities exact, without truncated subtractions.
Choosing the rational approximation, isolating roots and implementing
the two stack schedule are separate from the arithmetic result here.
-/

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Cubic

variable {n A C R T D Q U E F M N i j k : ℕ} {W : ZMod n}

def limit (A T : ℕ) := T/(A-2*T/A)

def Nearby (A R D Q U E F : ℕ) : Prop :=
  0<Q ∧ Q*R+F=A*U+E ∧ (2≤D → Q≤D ∧ (D+1)*(E+F)≤A)

def Band (A T D Q E F M : ℕ) : Prop :=
  2≤D ∧ Q*T+Q+F ≤ A*M+Q*D+E*(D/2) ∧
  A*M+2*Q+E ≤ Q*T+Q*(D/2)^2+F*(D/2)

def Root (A T Q U E F M i : ℕ) : Prop :=
  Q*i^3+F*i^2+(Q*T+U)*i = E*i^2+A*M*i+M

def Integral (Q U M i : ℕ) : Prop :=
  U*i+2*(Q*i) ≤ M ∧ Q*i ∣ M-U*i

def Found (A R T D Q U E F : ℕ) : Prop :=
  (∃ i k : ℕ, 0 < i ∧ i<R+A*k ∧ k≤1 ∧ i*(R+A*k)+k=T+i^2) ∨
  (∃ M i : ℕ, Band A T D Q E F M ∧ 0 < i ∧ i≤D/2 ∧
    Root A T Q U E F M i ∧ Integral Q U M i)

theorem shortNearby (A R D : ℕ) (few : D<2) : Nearby A R D 1 0 R 0 :=
  ⟨Nat.one_pos,by ring,fun h => False.elim (by omega)⟩

theorem thin (large : 64≤A) (budget : T^3≤A^4) : 8*(2*T/A)≤A := by
  have a : 0<A := by omega
  by_contra! lt
  have no := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left lt (by decide : (3:ℕ)≠0))
    (show 0<A^3 from Nat.pow_pos a)
  have hi := Nat.pow_le_pow_left (Nat.div_mul_le_self (2*T) A) 3
  have lo := Nat.mul_le_mul_left (A^4) (Nat.pow_le_pow_left large 2)
  linarith only [no,hi,budget,lo]

theorem small (large : 64≤A) (budget : T^3≤A^4) :
    2*(limit A T)^3<3*A ∧ limit A T<A := by
  have a : 0<A := by omega
  have v := thin large budget
  have gap : 7*A ≤ 8*(A-2*T/A) := by omega
  have h : limit A T*(A-2*T/A)≤T := Nat.div_mul_le_self T (A-2*T/A)
  have d : 7*A*limit A T ≤ 8*T := by
    linarith only [h,Nat.mul_le_mul_right (limit A T) gap]
  have u : 343*(limit A T)^3≤512*A := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<A^3 from Nat.pow_pos a)
    linarith only [Nat.pow_le_pow_left d 3,budget]
  have s : 2*(limit A T)^3<3*A := by omega
  refine ⟨s,?_⟩
  by_contra! le
  linarith only [s,a,Nat.pow_le_pow_left le 3,
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left large 2)]

theorem box (large : 64≤A) (budget : T^3≤A^4)
    (ord : i≤j) (prod : i*j+k=T) (add : i+j=R+A*k) (late : 2≤k) :
    i*k≤limit A T := by
  have a : 0<A := by omega
  have v := thin large budget
  have q : i*k≤2*T/A := by
    rw [Nat.le_div_iff_mul_le a]
    linarith only [Nat.mul_le_mul_left i ord,Nat.zero_le (i*R),Nat.zero_le k,
      congrArg (fun z : ℕ => i*z) add,prod]
  have x : i≤2*T/A := (Nat.le_mul_of_pos_right i (by omega : 0<k)).trans q
  have y : i≤2*T/A*k := x.trans (Nat.le_mul_of_pos_right _ (by omega : 0<k))
  have z := congrArg (fun w : ℕ => w*k) (Nat.sub_add_cancel (by omega : 2*T/A≤A))
  have size : (A-2*T/A)*k≤j := by
    rw [Nat.add_mul] at z
    omega
  unfold limit
  rw [Nat.le_div_iff_mul_le (by omega : 0<A-2*T/A)]
  linarith only [Nat.mul_le_mul_left i size,prod,Nat.zero_le k]

theorem width (room : 2*D^3<3*A) (q : Q≤D) (error : (D+1)*(E+F)≤A) :
    Q*(D/2)^2+Q*D+(E+F)*(D/2)<A+3*Q := by
  have half : 2*(D/2)≤D := by omega
  have diag : 12*D≤D^2+36 := by
    have z : 12*(D:ℤ)≤(D:ℤ)^2+36 := by linarith only [sq_nonneg ((D:ℤ)-6)]
    exact_mod_cast z
  have a : 3*(D/2)^2+3*D ≤ D^2+9 := by
    linarith only [diag,Nat.pow_le_pow_left half 2]
  have b : 2*Q*((D/2)^2+D)<A+6*Q := by
    linarith only [room,Nat.mul_le_mul_left Q a,Nat.mul_le_mul_right (D^2) q]
  linarith only [b,error,Nat.mul_le_mul_right (E+F) half,Nat.zero_le E,Nat.zero_le F]

theorem atMost (room : 2*D^3<3*A) (q : Q≤D) (error : (D+1)*(E+F)≤A)
    (left : Band A T D Q E F M) (right : Band A T D Q E F N) : N≤M := by
  by_contra! more
  have l := left.2.1
  have r := right.2.2
  have t := Nat.mul_le_mul_left A (show M+1≤N from more)
  linarith only [width room q error,l,r,t,Nat.zero_le E,Nat.zero_le F]

theorem single (room : 2*D^3<3*A) (q : Q≤D) (error : (D+1)*(E+F)≤A)
    (left : Band A T D Q E F M) (right : Band A T D Q E F N) : M=N :=
  le_antisymm (atMost room q error right left) (atMost room q error left right)

theorem oneSlot (large : 64≤A) (budget : T^3≤A^4)
    (near : Nearby A R (limit A T) Q U E F)
    (left : Band A T (limit A T) Q E F M) (right : Band A T (limit A T) Q E F N) :
    M=N :=
  single (small large budget).1 (near.2.2 left.1).1 (near.2.2 left.1).2 left right

theorem integral_iff (pos : 0<Q) (hi : 0 < i) :
    Integral Q U M i ↔ ∃ k : ℕ, 2≤k ∧ M=i*(U+Q*k) := by
  constructor
  · rintro ⟨le,k,e⟩
    have paid := Nat.sub_add_cancel (by omega : U*i≤M)
    rw [e] at paid
    refine ⟨k,?_,?_⟩
    · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos hi)
      linarith only [le,paid]
    · linarith only [paid]
  · rintro ⟨k,h,rfl⟩
    unfold Integral
    rw [show i*(U+Q*k)=U*i+Q*i*k by ring,Nat.add_sub_cancel_left]
    exact ⟨by linarith only [Nat.mul_le_mul_left (Q*i) h],dvd_mul_right _ _⟩

theorem balance (close : Q*R+F=A*U+E) (prod : i*j+k=T) (add : i+j=R+A*k)
    (pay : M=i*(U+Q*k)) :
    A*M+Q*k+E*i = Q*T+Q*i^2+F*i := by
  rw [pay,← prod]
  linarith only [congrArg (fun z : ℕ => Q*i*z) add,congrArg (fun z : ℕ => z*i) close]

theorem capture (hi : 0 < i) (late : 2≤k) (bound : i*k≤D)
    (eq : A*M+Q*k+E*i = Q*T+Q*i^2+F*i) :
    Band A T D Q E F M ∧ i≤D/2 := by
  have cut : i≤D/2 := by have h := Nat.mul_le_mul_left i late; omega
  have top : k≤D := (Nat.le_mul_of_pos_left k hi).trans bound
  refine ⟨⟨late.trans top,?_,?_⟩,cut⟩
  · linarith only [eq,Nat.mul_le_mul_left Q top,Nat.mul_le_mul_left E cut,
      Nat.le_mul_of_pos_right F hi,Nat.le_mul_of_pos_right Q (Nat.pow_pos hi : 0 < i^2)]
  · linarith only [eq,Nat.mul_le_mul_left Q late,Nat.le_mul_of_pos_right E hi,
      Nat.mul_le_mul_left Q (Nat.pow_le_pow_left cut 2),Nat.mul_le_mul_left F cut]

theorem cubic (pay : M=i*(U+Q*k)) (eq : A*M+Q*k+E*i = Q*T+Q*i^2+F*i) :
    Root A T Q U E F M i := by
  unfold Root
  linarith only [congrArg (fun z : ℕ => z*i) eq,pay]

theorem recover (pos : 0<Q) (hi : 0 < i) (close : Q*R+F=A*U+E)
    (root : Root A T Q U E F M i) (test : Integral Q U M i) :
    ∃ k : ℕ, 2≤k ∧ i*(R+A*k)+k=T+i^2 := by
  obtain ⟨k,late,pay⟩ := (integral_iff pos hi).mp test
  refine ⟨k,late,?_⟩
  unfold Root at root
  rw [pay] at root
  apply Nat.mul_left_cancel (Nat.mul_pos pos hi)
  linarith only [root,congrArg (fun z : ℕ => z*i^2) close]

theorem ordered (large : 64≤A) (budget : T^3≤A^4)
    (near : Nearby A R (limit A T) Q U E F) (hi : 0 < i) (ord : i≤j)
    (prod : i*j+k=T) (add : i+j=R+A*k) :
    Found A R T (limit A T) Q U E F := by
  by_cases late : 2≤k
  · let M := i*(U+Q*k)
    have pay : M=i*(U+Q*k) := rfl
    have eq := balance near.2.1 prod add pay
    obtain ⟨band,cut⟩ := capture hi late (box large budget ord prod add late) eq
    exact Or.inr ⟨M,i,band,hi,cut,cubic pay eq,(integral_iff near.1 hi).mpr ⟨k,late,pay⟩⟩
  left
  exact ⟨i,k,hi,by omega,by omega,by rw [← add,← prod];ring⟩

theorem witness (big : 1<n) (a : 0<A) (eq : n-1=A*C) (decomp : C=R+A*T)
    (hi : 0 < i) (short : i<R+A*k) (root : i*(R+A*k)+k=T+i^2) : ¬n.Prime := by
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le short.le
  have hj : 0<j := by omega
  have prod : i*j+k=T := by rw [e] at root;linarith only [root]
  have price : n=1+A*(R+A*T) := by rw [← decomp,← eq];omega
  have both : n=(1+A*i)*(1+A*j) := by
    linarith only [price,congrArg (fun z : ℕ => A*z) e,congrArg (fun z : ℕ => A^2*z) prod]
  have t : 1<1+A*i := by have g := Nat.mul_pos a hi; omega
  have y : 1<1+A*j := by have g := Nat.mul_pos a hj; omega
  have less : 1+A*i<n := by
    rw [both]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left y (show 0<1+A*i by omega)
  intro pr
  exact (pr.eq_one_or_self_of_dvd _ (show 1+A*i ∣ n from ⟨_,both⟩)).elim
    (ne_of_gt t) (ne_of_lt less)

theorem excludes (big : 1<n) (large : 64≤A) (budget : T^3≤A^4)
    (eq : n-1=A*C) (decomp : C=R+A*T)
    (near : Nearby A R (limit A T) Q U E F)
    (hit : Found A R T (limit A T) Q U E F) : ¬n.Prime := by
  rcases hit with ⟨i,k,hi,h,_,r⟩|⟨M,i,_,hi,cut,root,test⟩
  · exact witness big (by omega) eq decomp hi h r
  obtain ⟨k,late,r⟩ := recover near.1 hi near.2.1 root test
  have th := (small large budget).2
  have pay := Nat.mul_le_mul_left A late
  exact witness big (by omega) eq decomp hi (by omega) r

theorem criterion (big : 1<n) (large : 64≤A) (budget : T^3≤A^4)
    (eq : n-1=A*C) (decomp : C=R+A*T) (r : R≤A)
    (near : Nearby A R (limit A T) Q U E F)
    (nonzero : W ≠ 0) (rows : Interval.Rows A W) :
    n.Prime ↔ ¬Found A R T (limit A T) Q U E F := by
  constructor
  · exact fun pr h => excludes big large budget eq decomp near h pr
  intro missed
  obtain ⟨p,pr,d,fixed⟩ := Direct.focus (by omega) nonzero
  by_contra wrong
  have lt : p<n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) d)
    (fun h => wrong (h ▸ pr))
  obtain ⟨_,i,j,k,_,_,hi,hj,_,_,_,_,prod,add⟩ :=
    Interval.pair big pr.one_lt lt d eq decomp r (Interval.block big pr fixed eq rows)
  apply missed
  rcases le_total i j with u|u
  · exact ordered large budget near hi u prod add
  have prod' : j*i+k=T := by rw [Nat.mul_comm j i];exact prod
  have add' : j+i=R+A*k := by rw [Nat.add_comm j i];exact add
  exact ordered large budget near hj u prod' add'

end BitRace.PowerClass.Stretch.Sparse.Descend.Door.PairedWindow.Seed.Cubic
