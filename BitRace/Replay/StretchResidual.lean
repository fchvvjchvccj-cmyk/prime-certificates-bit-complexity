import BitRace.Replay.StretchPairCap

/-! A family of genuine survivors for every fixed positive small-factor
modulus. The two factors are coprime, and the product is not a square,
a three-term equal-gap number, or a positive nineteen-slot report.
The construction is a test of the residual contract, not a lower bound
for arbitrary finite-state observers. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Blind

def product (u : ℕ) := (u+1)*(4*u+1)
def radius (a : ℕ) := 2*(4*a+1)+2
def guard (K a : ℕ) := 27*((27*a^2)^12+((2^K)^radius a)^12)

variable {K J j m a u n t : ℕ}

theorem one_mod (d : m ∣ u) : product u ≡ 1 [MOD m] := by
  have h : u ≡ 0 [MOD m] := Nat.mod_eq_zero_of_dvd d
  simpa only [product,mul_zero,zero_add,one_mul] using
    (h.add (Nat.ModEq.refl 1)).mul ((h.mul_left 4).add (Nat.ModEq.refl 1))

theorem coprime (d : m ∣ u) : (product u).Coprime m := by
  rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec]
  have h : product u % m = 1 % m := one_mod d
  rw [h,← Nat.gcd_rec,Nat.gcd_one_right]

theorem separate (d : 3 ∣ u) : (u+1).Coprime (4*u+1) := by
  have left : (u+1).Coprime 3 := by
    obtain ⟨z,rfl⟩ := d
    rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec,add_comm (3*z),
      Nat.add_mul_mod_self_left]
    decide
  have rel : Nat.gcd (u+1) (4*u+1) ∣ 3 := by
    have l := Nat.gcd_dvd_left (u+1) (4*u+1)
    have r := Nat.gcd_dvd_right (u+1) (4*u+1)
    have extra := Nat.dvd_sub (l.trans (Nat.dvd_mul_left _ 4)) r
    rwa [show 4*(u+1)-(4*u+1) = 3 by omega] at extra
  exact Nat.dvd_one.mp ((Nat.dvd_gcd (Nat.gcd_dvd_left (u+1) (4*u+1)) rel).trans
    (by rw [left.gcd_eq_one]))

theorem composite (pos : 0 < u) : ¬ (product u).Prime := by
  intro hp
  have h := (Nat.dvd_prime hp).mp (Nat.dvd_mul_right (u+1) (4*u+1))
  have gt : u+1 < product u := by
    unfold product
    exact lt_mul_of_one_lt_right (by omega) (by omega)
  rcases h with small|equal
  · omega
  · exact gt.ne equal

theorem gaps (pos : 0 < u) (v : ℕ) : product u ≠ v*(v*1+1)+1 := by
  rw [mul_one]
  have e : product u = 4*u^2+5*u+1 := by unfold product;ring
  rcases le_or_gt v (2*u) with lo|hi
  · have bound := Nat.mul_le_mul lo (Nat.add_le_add_right lo 1)
    rw [show 2*u*(2*u+1) = 4*u^2+2*u by ring] at bound
    omega
  · have step : 2*u+1 ≤ v := hi
    have bound := Nat.mul_le_mul step (Nat.add_le_add_right step 1)
    rw [show (2*u+1)*(2*u+1+1) = 4*u^2+6*u+2 by ring] at bound
    omega

theorem nonsquare (pos : 0 < u) (v : ℕ) : product u ≠ v^2 := by
  have e : product u = 4*u^2+5*u+1 := by unfold product;ring
  rcases le_or_gt v (2*u+1) with lo|hi
  · have bound := Nat.pow_le_pow_left lo 2
    rw [show (2*u+1)^2 = 4*u^2+4*u+1 by ring] at bound
    omega
  · have step : 2*u+1+1 ≤ v := hi
    have bound := Nat.pow_le_pow_left step 2
    rw [show (2*u+1+1)^2 = 4*u^2+8*u+4 by ring] at bound
    omega

theorem lower (ha : 0 < a) (j : ℕ) :
    K*(2*j) < (product (a*(2^K)^j)).size := by
  rw [Nat.lt_size,pow_mul,mul_comm 2,pow_mul,pow_two,product]
  have h : (2^K)^j ≤ a*(2^K)^j :=
    (one_mul _).symm.le.trans (Nat.mul_le_mul_right _ ha)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem upper (hk : 0 < K) (a j : ℕ) :
    (product (a*(2^K)^j)).size ≤ K*(2*j+2*(4*a+1)) := by
  let c := 4*a+1
  let t := (2^K)^j
  have pos : 0 < t := by unfold t;positivity
  have gt : c < (2^K)^c :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (Nat.one_lt_two_pow hk.ne') _)
  have lim : 4*(a*t)+1 < t*(2^K)^c := by
    calc
      _ ≤ t*c := by rw [show t*c = 4*(a*t)+t by unfold c;ring];omega
      _ < _ := Nat.mul_lt_mul_of_pos_left gt pos
  rw [Nat.size_le,show 2*j+2*(4*a+1) = (j+c)*2 by unfold c;ring,
    pow_mul,pow_mul,pow_add,pow_two,product]
  have first : a*t+1 < t*(2^K)^c := by omega
  exact Nat.mul_lt_mul_of_lt_of_lt first lim

theorem length (hk : 0 < K) (ha : 0 < a) (j : ℕ)
    (width : J = ((product (a*(2^K)^j)).size+K+1)/K) :
    2*j < J ∧ J-2*j ≤ radius a := by
  have low := lower (K:=K) ha j
  have hi := upper hk a j
  have fit : K*J ≤ (product (a*(2^K)^j)).size + K+1 := by
    rw [width]
    exact Nat.mul_div_le _ _
  have start : 2*j+1 ≤ J := by
    rw [width,Nat.le_div_iff_mul_le hk,mul_comm (2*j+1),Nat.mul_add,Nat.mul_one]
    omega
  have stop : J ≤ 2*j+2*(4*a+1)+2 := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [Nat.mul_add]
    omega
  unfold radius
  omega

end BitRace.PowerClass.Stretch.Nineteen.Blind

/-! D = A B^j + 1 divides the composite input. Multiplying by A^2
converts the Montgomery scale B^J to the bounded residue B^(J-2j)
modulo D. This makes either low-order rejection impossible for large j. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Blind

variable {K J j m a u n x y : ℕ}

theorem square_one (hu : 0 < u) : u^2 ≡ 1 [MOD u+1] := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  rw [show (v+1)^2 = 1+(v+1+1)*v by ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem reduce_scale (hu : 0 < a*(2^K)^j) (len : 2*j < J) :
    a^2*(2^K)^J ≡ (2^K)^(J-2*j) [MOD a*(2^K)^j+1] := by
  have eq : (2^K)^J = ((2^K)^j)^2*(2^K)^(J-2*j) := by
    rw [← pow_mul (2^K) j 2,mul_comm j,← pow_add,Nat.add_sub_of_le len.le]
  rw [eq,← mul_assoc,← mul_pow]
  simpa only [one_mul] using (square_one hu).mul_right ((2^K)^(J-2*j))

theorem small_left (hx : x ≤ 27) :
    x*(x*a^2)^12 ≤ guard K a := by
  apply Nat.mul_le_mul hx
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hx) _).trans (Nat.le_add_right _ _)

theorem small_right (hx : x ≤ 27) (len : J-2*j ≤ radius a) :
    x*((2^K)^(J-2*j))^12 ≤ guard K a := by
  apply Nat.mul_le_mul hx
  have step := Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr (by positivity : (2:ℕ)^K ≠ 0)) len
  exact (Nat.pow_le_pow_left step _).trans (Nat.le_add_left _ _)

theorem blocked (hu : 0 < a*(2^K)^j) (factor : 19 ∣ a)
    (large : guard K a < a*(2^K)^j+1)
    (len : 2*j < J) (stop : J-2*j ≤ radius a) (raw : x=19 ∨ x=27)
    (scaled : x ≡ y*(2^K)^J [MOD product (a*(2^K)^j)]) :
    ¬ y^12*x ≡ x [MOD product (a*(2^K)^j)] := by
  intro reject
  let d := a*(2^K)^j+1
  let s := (2^K)^(J-2*j)
  have div : d ∣ product (a*(2^K)^j) := Nat.dvd_mul_right _ _
  have transform : x*a^2 ≡ y*s [MOD d] := calc
    _ ≡ y*(2^K)^J*a^2 [MOD d] := (scaled.of_dvd div).mul_right _
    _ = y*(a^2*(2^K)^J) := by ring
    _ ≡ y*s [MOD d] := (reduce_scale hu len).mul_left _
  have hold : x*(x*a^2)^12 ≡ x*s^12 [MOD d] := calc
    _ ≡ x*(y*s)^12 [MOD d] := (transform.pow 12).mul_left _
    _ = y^12*x*s^12 := by rw [mul_pow,← mul_assoc,mul_comm x]
    _ ≡ x*s^12 [MOD d] := (reject.of_dvd div).mul_right _
  have upper : x ≤ 27 := by omega
  have eq : x*(x*a^2)^12 = x*s^12 :=
    hold.eq_of_lt_of_lt ((small_left upper).trans_lt large)
      ((small_right upper stop).trans_lt large)
  have result : x*a^2 = s :=
    (Nat.pow_left_inj (by decide : 12 ≠ 0)).mp (Nat.eq_of_mul_eq_mul_left (by omega) eq)
  have hit : 19 ∣ s := by
    rw [← result]
    exact (factor.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans (Nat.dvd_mul_left _ _)
  have prime : Nat.Prime 19 := by decide
  have small : 19 ∣ 2^K := prime.dvd_of_dvd_pow (n:=J-2*j) hit
  exact (by decide : ¬ 19 ∣ 2) (prime.dvd_of_dvd_pow small)

theorem not_flagged (low : n % 2^K = 1) (res : n % 19 = 1)
    (fit : n < (2^K)^J) (x : ℕ) (i : Slot) :
    Mux.inspect K J n x i = .miss := by
  have no : reported K J n x i ≠ true := by
    intro hit
    exact (by decide : (1:ℕ) ≠ 4) (res.symm.trans ((reports_iff fit).mp hit).1.2)
  rw [Mux.inspect,Mux.which,low,show Mux.pick 1 = false by decide +kernel,
    ite_eq_right (by decide),ite_eq_right no]

theorem grows (hk : 0 < K) (ha : 0 < a) (j : ℕ) : j < a*(2^K)^j := by
  have lo : 2 ≤ 2^K := Nat.one_lt_two_pow hk.ne'
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left lo _)).trans_le
    ((one_mul _).symm.le.trans (Nat.mul_le_mul_right _ ha))

end BitRace.PowerClass.Stretch.Nineteen.Blind

/-! Every member misses the fixed modulus, ternary, low-order, pair and
nineteen-slot screens. The construction allows the input width threshold
to be chosen after the modulus and the block width. -/
namespace BitRace.PowerClass.Stretch.Nineteen.Blind

structure Survives (K m n J : ℕ) : Prop where
  width : J = (n.size + K + 1)/K
  odd : Odd n
  composite : ¬ n.Prime
  factors : ∃ p q : ℕ, 1 < p ∧ 1 < q ∧ p.Coprime q ∧ n=p*q
  unbalanced : ∀ v : ℕ, n ≠ v^2
  spacing : ∀ v : ℕ, n ≠ v*(v*1+1)+1
  clear : n.Coprime m
  low : n % 2^K = 1
  res : n % 19 = 1
  missed : ∀ x i, Mux.inspect K J n x i = .miss
  guard : ∀ x y : ℕ, (x=19 ∨ x=27) → x ≡ y*(2^K)^J [MOD n] →
    ¬ y^12*x ≡ x [MOD n]

theorem all_fixed {K m : ℕ} (hk : 0 < K) (hm : 0 < m) (b : ℕ) :
    ∃ n J : ℕ, b ≤ n.size ∧ Survives K m n J := by
  let a := 57*m
  let j := guard K a + b + 1
  let u := a*(2^K)^j
  let n := product u
  let J := (n.size+K+1)/K
  have ha : 0 < a := by unfold a;omega
  have hj : 0 < j := by unfold j;omega
  have big : j < u := grows hk ha _
  have hu : 0 < u := hj.trans big
  have high : b ≤ n.size := by
    have start := lower (K:=K) ha j
    have l : 2*j ≤ K*(2*j) := (one_mul _).symm.le.trans (Nat.mul_le_mul_right (2*j) hk)
    have base : b ≤ j := by unfold j;omega
    exact (show b ≤ K*(2*j) by omega).trans start.le
  have digits : J = (n.size+K+1)/K := rfl
  have ext : 2*j < J ∧ J-2*j ≤ radius a := length hk ha j digits
  have mdiv : m ∣ u := (Nat.dvd_mul_left m 57).trans (Nat.dvd_mul_right _ _)
  have three : 3 ∣ u := (show 3 ∣ 57 by decide).trans
    ((Nat.dvd_mul_right 57 m).trans (Nat.dvd_mul_right _ _))
  have prime : 19 ∣ a := (show 19 ∣ 57 by decide).trans (Nat.dvd_mul_right _ _)
  have disp : 2^K ∣ u := (dvd_pow_self _ hj.ne').trans (Nat.dvd_mul_left _ _)
  have two : 2 ∣ u := (dvd_pow_self _ hk.ne').trans disp
  have odd : Odd n := Nat.odd_iff.mpr (one_mod two)
  have low : n % 2^K = 1 := (show n % 2^K = 1 % 2^K from one_mod disp).trans
    (Nat.mod_eq_of_lt (Nat.one_lt_two_pow hk.ne'))
  have res : n % 19 = 1 := one_mod (prime.trans (Nat.dvd_mul_right _ _))
  have fit := (stream_time J n hk odd.pos digits).2
  have huge : guard K a < u+1 := by
    have l : guard K a < j := by unfold j;omega
    omega
  refine ⟨n,J,high,digits,odd,composite hu,?_,nonsquare hu,gaps hu,coprime mdiv,low,res,
    not_flagged low res fit,?_⟩
  · exact ⟨u+1,4*u+1,by omega,by omega,separate three,rfl⟩
  · intro x y raw scaled
    exact blocked hu prime huge ext.1 ext.2 raw scaled

theorem Survives.decoded {K m n J x : ℕ} (h : Survives K m n J) (raw : x=19 ∨ x=27) :
    ¬ ((x:ZMod n)*(↑((2^K)^J : ℕ) : ZMod n)⁻¹).val^12*x ≡ x [MOD n] := by
  let : NeZero n := ⟨h.odd.pos.ne'⟩
  have cp : ((2^K)^J).Coprime n := ((Nat.coprime_two_left.mpr h.odd).pow_left K).pow_left J
  apply h.guard x _ raw
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
    mul_assoc,mul_comm (_ : ZMod n)⁻¹,ZMod.coe_mul_inv_eq_one _ cp,mul_one]

end BitRace.PowerClass.Stretch.Nineteen.Blind
