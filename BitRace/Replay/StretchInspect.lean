import BitRace.Replay.StretchFork

/-! The negative exit is reached on an unbounded family, with no
advice beyond the two fixed payloads for 19 and 209. The samples
in the underlying frame are untouched. In particular a 19th root test
is not being treated as proof of primality. -/
namespace BitRace.PowerClass.Stretch.Sparse.Fork
open Seek Finset
variable {K J n s y i j d : ℕ}

def small : Bits := [true,true,false,false]
def large : Bits := [true,false,false,false,true,false,true]

theorem payload : nat small=19 ∧ nat large=209 ∧ nat large=nat small*11 ∧
    2*small.length+1≤15 ∧ 2*large.length+1≤15 ∧ small.length+large.length≤40 := by decide

def sample (y : ℕ) := total y 19 * total y 11

theorem backstep (a : d∣total y i) (b : d∣total y (j+i)) :
    d∣total y j := by
  have eq : total y (j+i) = total y j+y^j * total y i := by
    rw [total,sum_range_add,total,total,mul_sum]
    simp only [pow_add]
  rw [eq] at b
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right a _)).mpr b

theorem coprime (y : ℕ) : (total y 19).Coprime (total y 11) := by
  let d := (total y 19).gcd (total y 11)
  have a : d∣total y 19 := Nat.gcd_dvd_left _ _
  have b : d∣total y 11 := Nat.gcd_dvd_right _ _
  have e := backstep (j:=8) b a
  have f := backstep (j:=3) e b
  have g := backstep (j:=5) f e
  have k := backstep (j:=2) f g
  have o := backstep (j:=1) k f
  exact Nat.eq_one_of_dvd_one (show d∣1 by simpa [total] using o)

theorem multiple (y : ℕ) : sample y ∣ total y 209 := by
  have m (a b : ℕ) : total y a ∣ total y (a*b) := ⟨total (y^a) b,refine_sum y a b⟩
  exact (coprime y).mul_dvd_of_dvd_of_dvd (m 19 11) (m 11 19)

theorem sizes (big : 4≤y) (j : ℕ) :
    y^j≤total y (j+1) ∧ 3*total y (j+1)≤4*y^j := by
  constructor
  · rw [total,geom_sum_succ']
    exact Nat.le_add_right _ _
  · have gt : 1≤y := by omega
    have eq : total y (j+1)*(y-1)+1=y^j*y := by
      simpa only [Nat.sub_add_cancel gt,total,pow_succ] using geom_sum_mul_add (y-1) (j+1)
    have h := Nat.mul_le_mul_left (total y (j+1)) (show 3*y≤4*(y-1) by omega)
    exact Nat.le_of_mul_le_mul_left (show y*(3*total y (j+1)) ≤ y*(4*y^j) by
      linarith only [h,eq]) (by omega)

theorem interval (big : 4≤y) :
    y^28≤sample y ∧ sample y<2*y^28 := by
  obtain ⟨lo,hi⟩ := sizes big 18
  obtain ⟨lo',hi'⟩ := sizes big 10
  have h : y^28 = y^18*y^10 := pow_add y 18 10
  have pos : 0<y^28 := by positivity
  rw [sample]
  refine ⟨h.trans_le (Nat.mul_le_mul lo lo'),?_⟩
  have cmp := Nat.mul_le_mul hi hi'
  linarith only [h,pos,cmp]


theorem datum (big : 2≤K) (s : ℕ) :
    let y := (2^K)^(s+1)
    ∃ m, sample y = 1+y*m ∧ m%2^K=2 := by
  let y := (2^K)^(s+1)
  have a : y=2^K*(2^K)^s := pow_succ' _ _
  have x : total y 18 % 2^K=1 := constant (by omega) s 17
  have z : total y 10 % 2^K=1 := constant (by omega) s 9
  have lim : 2<2^K := lt_of_lt_of_le (by decide : 2<2^2)
    (Nat.pow_le_pow_right (by decide) big)
  refine ⟨total y 18+total y 10+y*(total y 18*total y 10),?_,?_⟩
  · change sample y=_
    rw [sample,show (19:ℕ)=18+1 from rfl,show (11:ℕ)=10+1 from rfl,
      recurrence y 18,recurrence y 10];ring
  · have eq : 2^K ∣ y*(total y 18*total y 10) :=
      dvd_mul_of_dvd_left (show 2^K ∣ y from ⟨(2^K)^s,a⟩) _
    rw [Nat.add_mod _ (y*_ ),Nat.mod_eq_zero_of_dvd eq,add_zero,Nat.mod_mod,
      Nat.add_mod,x,z,Nat.mod_eq_of_lt lim]

theorem value5 (y : ℕ) (eq : (y : ZMod 11)=5) :
    (sample y : ZMod 11)=2 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let z : ZMod 11 := 5
  have red (i t : ℕ) (c : z^i-1=(t : ZMod 11)*(z-1)) :
      (∑ j ∈ range i,z^j)=(t : ZMod 11) := by
    apply mul_right_cancel₀ (show z-1≠0 by unfold z;decide)
    rw [geom_sum_mul,c]
  have a := red 19 2 (by unfold z;decide)
  have b := red 11 1 (by unfold z;decide)
  change (y : ZMod 11)=z at eq
  simp only [sample,total,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,eq,a,b]
  decide

theorem residue (y : ℕ) (eq : (y : ZMod 11)=5) :
    exclude (sample y : ZMod 11)=true := by
  rw [value5 y eq]
  decide

theorem pivot (K s i : ℕ) (link : K*(s+1)=10*i+4) :
    (((2^K)^(s+1) : ℕ) : ZMod 11)=5 := by
  rw [← pow_mul,link,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_mul,
    show (2:ZMod 11)^10=1 by decide,one_pow,one_mul]
  decide

theorem hit_dvd [NeZero n] (odd : Odd n) (K J y : ℕ) (bs : Bits) :
    Atlas.hit K J (y : ZMod n) bs=true ↔ n ∣ total y (nat bs) := by
  rw [Atlas.sum_zero odd,← ZMod.natCast_eq_zero_iff]
  simp only [total,Nat.cast_sum,Nat.cast_pow]


theorem family (k : 3≤K) (s i : ℕ) (link : K*(s+1)=10*i+4)
    (hn : n=sample ((2^K)^(s+1))) :
    let J := 28*(s+1)+1
    1<n ∧ Odd n ∧ n.size=K*(s+1)*28+1 ∧ J=(n.size+K+1)/K ∧
    3*n ≤ (2^K)^J ∧ ∀ [NeZero n], test K J 11 n small large=true := by
  let y := (2^K)^(s+1)
  let j := 28*(s+1)+1
  have rad : 8≤2^K := Nat.pow_le_pow_right (by decide : 0<2) k
  have big : 4≤y := (show 4≤2^K by omega).trans (by
    unfold y
    simpa only [pow_one] using Nat.pow_le_pow_right (by positivity : 0<2^K) (by omega : 1≤s+1))
  have eq : n=sample y := hn
  obtain ⟨m,dig,lim⟩ := datum (K:=K) (by omega) s
  have shape : n=1+(2^K)^(s+1)*m := hn.trans dig
  have pow : y^28=2^(K*(s+1)*28) := by unfold y;rw [← pow_mul,← pow_mul,mul_assoc K]
  obtain ⟨lo,hi⟩ := interval big
  rw [← eq] at lo hi
  have sz : n.size=K*(s+1)*28+1 := by
    refine le_antisymm (Nat.size_le.mpr ?_) (Nat.lt_size.mpr ?_)
    · rw [pow_succ',← pow];exact hi
    · rw [← pow];exact lo
  have jb : j=(n.size+K+1)/K := by
    rw [sz,show K*(s+1)*28+1+K+1=2+K*j by dsimp [j];ring,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega : 2<K),zero_add]
  have room : 3*n ≤ (2^K)^j := by
    have u : (2^K)^j=y^28*2^K := by unfold y j;rw [pow_succ,mul_comm 28,pow_mul (2^K)]
    rw [u]
    have lower := Nat.mul_le_mul_left (y^28) rad
    omega
  have on : Odd n := by
    rw [shape,Nat.odd_iff,pow_succ',mul_assoc,show 2^K=2*2^(K-1)
      by conv => lhs;rw [← Nat.sub_add_cancel (by omega : 1≤K),pow_succ']]
    rw [mul_assoc,Nat.add_mul_mod_self_left]
  have pos : 1<n := lt_of_lt_of_le (one_lt_pow₀ (by omega : 1<y) (by decide)) lo
  refine ⟨pos,on,sz,jb,room,?_⟩
  intro ne
  have select : seed K j n true=y := selects (s:=s) (by unfold j;omega) (by omega)
    (show m%2^K≠0 by omega) shape
  have guard : exclude (n : ZMod 11)=true := by rw [hn];exact residue _ (pivot K s i link)
  have right : n∣total y (nat large) := by rw [payload.2.1,eq];exact multiple _
  have left : ¬n∣total y (nat small) := by
    rw [payload.1,eq]
    have h : 0<total y 19 := (pow_pos (by omega : 0<y) 18).trans_le (sizes big 18).1
    have g : 1<total y 11 :=
      (one_lt_pow₀ (by omega : 1<y) (by decide : (10:ℕ)≠0)).trans_le (sizes big 10).1
    exact Nat.not_dvd_of_pos_of_lt h (lt_mul_of_one_lt_right h g)
  change test K j 11 n _ _=true
  rw [test,select]
  simp only [reject,Bool.and_eq_true,Bool.not_eq]
  exact ⟨guard,mt (hit_dvd on K j y small).mp left,
    (hit_dvd on K j y large).mpr right⟩

end BitRace.PowerClass.Stretch.Sparse.Fork


namespace BitRace.PowerClass.Stretch.Sparse.Fork
open Wheel Replay Exchange
variable {K J n x m : ℕ} {I S : Type} {A : Adapter I K (5*K+1) m}
    {C : S → Cmd S} {go : Bool → S} {w a b : Bits} {tree : Tree}

theorem uniform [NeZero n] (e : Wire K) (hk : 16384≤K) (largeN : 8*K≤n.size)
    (odd : Odd n) (pos : 1<n) (room : 3*n ≤ (2^K)^J) (size : 0<J)
    (digits : J=(n.size+K+1)/K) (stored : x<2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    {t : ℕ} (paid : t≤n.size^2/400)
    (out : Runs C (go (test K J 11 n small large)) w
      (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (program A e 15 11 small large go C) (.inl (.count (.start (0,1)))) w
      (stack (Trim.frame A.raw J n x) a) b (timed (bill K J small large) tree) ∧
    (test K J 11 n small large=true → ¬n.Prime) ∧
    Belt.time K J n (bill K J small large+t) ≤ 16*n.size^2/25 := by
  obtain ⟨_,_,shape,sOK,wOK,limit⟩ := payload
  exact ⟨machine e (by omega) odd pos room size stored src small large sOK wOK out,
    safe odd (by decide) small large shape,cap hk largeN digits small large limit paid⟩

theorem fired (e : Wire K) (hk : 16384≤K) (s i : ℕ) (link : K*(s+1)=10*i+4)
    (hn : n=sample ((2^K)^(s+1))) (hj : J=28*(s+1)+1) (stored : x<2^K)
    (src : Source A.pro J n x (Trim.frame A.raw J n x))
    (out : Runs C (go true) w (stack (Trim.frame A.raw J n x) a) b tree) :
    Runs (program A e 15 11 small large go C) (.inl (.count (.start (0,1)))) w
      (stack (Trim.frame A.raw J n x) a) b (timed (bill K J small large) tree) ∧
    ¬n.Prime ∧ Belt.time K J n (bill K J small large) ≤ 16*n.size^2/25 := by
  subst J
  obtain ⟨big,odd,sz,jb,room,yes⟩ := family (by omega : 3≤K) s i link hn
  let _ : NeZero n := ⟨by omega⟩
  have start : 8*K≤n.size := by
    have lt := Nat.mul_le_mul_left K (show 1≤s+1 by omega)
    rw [mul_one] at lt
    omega
  have pass : test K (28*(s+1)+1) 11 n small large=true := yes
  obtain ⟨run,rule,clock⟩ := uniform (go:=go) (C:=C) (w:=w) (a:=a) (b:=b) (tree:=tree)
    e hk start odd big room (by omega) jb stored src (Nat.zero_le _) (by rw [pass];exact out)
  exact ⟨run,rule pass,clock⟩

theorem parameter (r : ℕ) :
    16384*(5*r+1)=10*(8192*r+1638)+4 := by omega

end BitRace.PowerClass.Stretch.Sparse.Fork
