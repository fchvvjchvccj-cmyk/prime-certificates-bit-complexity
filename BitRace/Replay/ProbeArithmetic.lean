import BitRace.Replay.ProbeCold

/-!
E3 probe payload. This file relates the finite bytecode's structural Shape
to an integer family and to the actual four tracks left on B. The decoding
functions are mathematical observers only: a kernel which needs to perform
any conversion, check or proof must pay the corresponding instructions.
-/

namespace BitRace.Replay.ProbeCold.Arithmetic

def val : Bits → ℕ
  | [] => 0
  | d::ds => 2*val ds + d.toNat

theorem canon (n : ℕ) : val n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h,val,ih,Nat.bit_val]

theorem small (w : Bits) : val w < 2^w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    rw [val,List.length_cons,pow_succ]
    cases d <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem unique (x y : Bits) (h : x.length = y.length) (a : val x = val y) : x = y := by
  induction x generalizing y with
  | nil =>
    exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons d x ih =>
    cases y with
    | nil => simp at h
    | cons e y =>
      rw [List.length_cons,List.length_cons] at h
      rw [val,val] at a
      have he : d=e := by
        cases d <;> cases e <;> simp only [Bool.toNat_false,Bool.toNat_true] at a <;>
          first | rfl | omega
      subst e
      exact congrArg (List.cons d) (ih y (by omega) (by omega))

theorem append_val (x y : Bits) : val (x++y) = val x + 2^x.length*val y := by
  induction x with
  | nil => simp [val]
  | cons d x ih =>
    rw [List.cons_append,val,val,List.length_cons,pow_succ,ih]
    ring

theorem ones (j : ℕ) : val (List.replicate j true)+1 = 2^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,val,Bool.toNat_true,pow_succ]
    omega

theorem complement (w : Bits) : val (inverted w)+val w+1 = 2^w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    change val ((!d)::inverted w) + val (d::w) + 1 = _
    rw [val,val,List.length_cons,pow_succ]
    cases d <;> simp at * <;> omega

theorem pad_bits (j a : ℕ) (bound : a < 2^j) :
    ∃ s : Bits, s.length=j ∧ val s = a := by
  induction j generalizing a with
  | zero =>
    have : a=0 := by rw [pow_zero] at bound; omega
    exact ⟨[],rfl,this.symm⟩
  | succ j ih =>
    rw [pow_succ] at bound
    obtain ⟨s,hs,vs⟩ := ih (a/2) (by omega)
    refine ⟨decide (a%2=1)::s, by rw [List.length_cons,hs], ?_⟩
    rw [val,vs]
    by_cases p : a%2=1
    · simp [p]; omega
    · have h0 : a%2=0 := by omega
      simp [h0]; omega

def lo (p : List Pair) := val (p.map Prod.fst)
def mi (p : List Pair) := val (p.map Prod.snd)
def sec (rows : List Tri) := val (rows.map (fun r => r.2.1))
def hi (p : List Pair) := sec (fields p).1
def decoded (p : List Pair) := lo p + 2^p.length*hi p

theorem lo_lt (p : List Pair) : lo p < 2^p.length := by
  simpa only [lo,List.length_map] using small (p.map Prod.fst)

theorem hi_lt (p : List Pair) : hi p < 2^p.length := by
  simpa only [hi,sec,fields,List.length_map,rows_length] using
    small ((fields p).1.map fun r => r.2.1)

theorem low_ones (f : Bool) (w : Bits) :
    allBits f w=true ↔ f=true ∧ val w+1=2^w.length := by
  induction w generalizing f with
  | nil => simp [allBits,val]
  | cons d w ih =>
    rw [allBits,ih,val,List.length_cons,pow_succ]
    cases d <;> simp <;> omega

theorem subtract_one (f : Flags) (a u : Bool) :
    a.toNat+2*(update f a u).debt.toNat =
      f.debt.toNat + u.toNat + (digit f a u).toNat := by
  simp only [update,digit]
  cases f.debt <;> cases a <;> cases u <;> rfl

theorem subtract_band (f : Flags) (p : List Pair) :
    lo p + 2^p.length * (compute f p).2.debt.toNat =
      f.debt.toNat + mi p + sec (compute f p).1 := by
  induction p generalizing f with
  | nil => simp [lo,mi,sec,compute,val]
  | cons h p ih =>
    obtain ⟨a,u⟩ := h
    specialize ih (update f a u)
    have step := subtract_one f a u
    unfold lo mi sec at ih ⊢
    simp only [compute,List.map_cons,val,List.length_cons,pow_succ',Nat.mul_assoc]
    omega

theorem q_balance (p : List Pair) :
    lo p + 2^p.length*(fields p).2.debt.toNat = 1+mi p+hi p :=
  subtract_band (initFlags (allBits true (p.map Prod.fst))) p

theorem high_digit (c : Bool) (r : Tri) :
    (upper c r).toNat+c.toNat=r.2.1.toNat+2*(debt c r).toNat := by
  unfold upper debt
  cases c <;> cases r.2.1 <;> rfl

theorem fits_value {c : Bool} {rs : List Tri} {x : Bits} (h : Fits c rs x) :
    val x + c.toNat = sec rs := by
  induction h with
  | done => rfl
  | @bit c r rs x _ ih =>
    have a := high_digit c r
    unfold sec at ih ⊢
    rw [List.map_cons,val,val]
    omega
  | @pad c r rs eq _ ih =>
    have a := high_digit c r
    rw [← eq,Bool.toNat_false] at a
    unfold sec at ih ⊢
    simp only [List.map_cons,val] at ih ⊢
    omega

theorem fits_of_value (c : Bool) (rs : List Tri) (a : ℕ) (eq : a+c.toNat = sec rs) :
    Fits c rs a.bits := by
  induction rs generalizing c a with
  | nil =>
    change a+c.toNat=0 at eq
    have z : a=0 := by omega
    have b : c=false := by cases c <;> simp at eq ⊢
    rw [b,z,Nat.zero_bits]
    exact .done
  | cons r rs ih =>
    have d := high_digit c r
    change a+c.toNat = 2*sec rs+r.2.1.toNat at eq
    have bound : (upper c r).toNat≤1 := by cases upper c r <;> decide
    have aeq : a=2*(a/2)+(upper c r).toNat := by omega
    have carry : a/2+(debt c r).toNat=sec rs := by omega
    have tail := ih (debt c r) (a/2) carry
    by_cases az : a=0
    · have zero : false=upper c r := by
        cases he : upper c r
        · rfl
        · rw [he,Bool.toNat_true] at aeq
          omega
      subst a
      exact .pad zero tail
    · have bits : a.bits=upper c r::(a/2).bits := by
        have atom : Nat.bit (upper c r) (a/2)=a := by rw [Nat.bit_val]; exact aeq.symm
        have cond : a/2=0 → upper c r=true := by
          intro hz
          cases he : upper c r
          · rw [he,Bool.toNat_false,hz] at aeq
            omega
          · rfl
        exact (congrArg Nat.bits atom).symm.trans (Nat.bits_append_bit _ _ cond)
      rw [bits]
      exact .bit tail

/-! Recognize the endpoints from the exact six-register finite monitor. -/

def extra : ℕ → Bool → ℕ
  | 0,_ => 0
  | _+1,d => d.toNat

def Marks (f g : Flags) (v j : ℕ) : Prop :=
  g.allLo=f.allLo ∧
  (g.zero=true ↔ f.zero=true ∧ v=0) ∧
  (g.full=true ↔ f.full=true ∧ v+1=2^j) ∧
  (g.pen=true ↔ f.pen=true ∧ v+1+extra j f.first=2^j)

theorem marks_cons (a u : Bool) (f g : Flags) (v j : ℕ)
    (h : Marks (update f a u) g v j) :
    Marks f g (2*v+(digit f a u).toNat) (j+1) := by
  obtain ⟨ho,hz,hf,hp⟩ := h
  have ex : extra j (update f a u).first = 0 := by cases j <;> rfl
  rw [ex] at hp
  unfold Marks
  rw [ho,hz,hf,hp,pow_succ,extra]
  simp only [update]
  cases digit f a u <;> cases f.first <;> simp <;> omega

theorem marks (f : Flags) (p : List Pair) :
    Marks f (compute f p).2 (sec (compute f p).1) p.length := by
  induction p generalizing f with
  | nil => simp [Marks,compute,sec,val,extra]
  | cons z t ih =>
    obtain ⟨a,u⟩ := z
    exact marks_cons a u f _ _ _ (ih (update f a u))

def Permit (P a b : ℕ) : Prop :=
  (b=0 → a+1=P) ∧ b+1≠P ∧ (b+2=P → a+1≠P)

theorem gate (p : List Pair) (big : 3 ≤ p.length) :
    bad (fields p).2=false ↔ Permit (2^p.length) (lo p) (hi p) := by
  let r := (fields p).2
  have m : Marks (initFlags (allBits true (p.map Prod.fst))) r (hi p) p.length :=
    marks _ _
  obtain ⟨ha,hz,hf,hp⟩ := m
  have e : extra p.length true = 1 := by
    cases h : p.length
    · omega
    · rfl
  have low : r.allLo=true ↔ lo p+1=2^p.length := by
    rw [ha]
    change allBits true (p.map Prod.fst)=true ↔ _
    rw [low_ones,List.length_map]
    exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
  simp only [initFlags,true_and,e] at hz hf hp
  change bad r=false ↔ _
  change r.pen=true ↔ hi p+2=2^p.length at hp
  unfold Permit Ne
  rw [← low,← hz,← hf,← hp]
  unfold bad
  cases r.allLo <;> cases r.zero <;> cases r.full <;> cases r.pen <;> decide

theorem radix_size {j : ℕ} (big : 3 ≤ j) : 8 ≤ 2^j ∧ 2^j%2=0 := by
  refine ⟨Nat.pow_le_pow_right (by decide : 0 < 2) big,?_⟩
  cases j with
  | zero => omega
  | succ i => rw [pow_succ,Nat.mul_mod_left]

theorem gate_numbers {P a b : ℕ} (big : 8 ≤ P) (even : P%2=0) (odd : a%2=1)
    (lt : a < P) (ht : b < P) :
    Permit P a b ↔ P-1 ≤ a+P*b ∧ a+P*b+3 ≤ P*(P-1) := by
  have prod : P*(P-1)+P=P*P := by
    calc
      _ = P*((P-1)+1) := by ring
      _ = P*P := by rw [Nat.sub_add_cancel (by omega : 1≤P)]
  have twice : P*(b+2)=P*b+2*P := by ring
  constructor
  · rintro ⟨zero,full,pen⟩
    constructor
    · by_cases z : b=0
      · rw [z,Nat.mul_zero]
        exact (by specialize zero z; omega)
      · have h := Nat.mul_le_mul_left P (by omega : 1≤b)
        rw [Nat.mul_one] at h
        omega
    · by_cases c : b+2=P
      · specialize pen c
        rw [c] at twice
        omega
      · have h := Nat.mul_le_mul_left P (by omega : b+3 ≤ P)
        rw [show P*(b+3)=P*b+3*P by ring] at h
        omega
  · rintro ⟨lower,upper⟩
    refine ⟨?_,?_,?_⟩
    · intro z
      rw [z,Nat.mul_zero] at lower
      omega
    · intro eq
      have c : P*(b+1) = P*b+P := by ring
      rw [eq] at c
      omega
    · intro eq
      rw [eq] at twice
      omega

theorem low_odd (p : List Pair) (h : ∃ d t, p = (true,d)::t) : lo p%2=1 := by
  obtain ⟨d,t,rfl⟩ := h
  change (2*lo t+1)%2=1
  omega

theorem range_iff (p : List Pair) (big : 3 ≤ p.length)
    (h : ∃ d t, p = (true,d)::t) :
    bad (fields p).2=false ↔ 2^p.length-1 ≤ decoded p ∧
      decoded p+3 ≤ 2^p.length*(2^p.length-1) := by
  obtain ⟨loP,even⟩ := radix_size big
  exact (gate p big).trans (gate_numbers loP even (low_odd p h) (lo_lt p) (hi_lt p))

/-! The identity n+1=P(P-1)Q comes from the two actual borrow bits. -/

def lowBlock (p : List Pair) := val (inverted (p.map Prod.fst))

theorem word_eval (p : List Pair) (x : Bits) :
    val (word p x)+1 =
      2^p.length * (1+lowBlock p + 2^p.length*(mi p + 2^p.length*val x)) := by
  rw [word,append_val,append_val,append_val]
  have inv : (inverted (p.map Prod.fst)).length=p.length := by
    rw [inverted,List.length_map,List.length_map]
  rw [inv,List.length_replicate,List.length_map]
  unfold lowBlock mi
  have one := ones p.length
  calc
    _ = (val (List.replicate p.length true)+1) + 2^p.length *
        (val (inverted (p.map Prod.fst))+2^p.length*
          (val (p.map Prod.snd)+2^p.length*val x)) := by ring
    _ = _ := by rw [one]; ring

theorem identity {P A B L U X c : ℕ} (pos : 0 < P)
    (low : L+A+1=P) (middle : A+P*c=1+U+B) (high : X+c=B) :
    1+L+P*(U+P*X) = (P-1)*(A+P*B) := by
  apply Nat.add_right_cancel (m:=A+P*B)
  calc
    _ = (L+A+1)+P*(U+B)+P*P*X := by ring
    _ = P*(1+U+B)+P*P*X := by rw [low]; ring
    _ = P*(A+P*(X+c)) := by rw [← middle]; ring
    _ = ((P-1)+1)*(A+P*B) := by rw [high,Nat.sub_add_cancel pos]
    _ = _ := by ring

theorem value_shape {p : List Pair} {x : Bits}
    (ok : Fits (fields p).2.debt (fields p).1 x) :
    val (word p x)+1 = 2^p.length*(2^p.length-1)*decoded p := by
  have sum : lowBlock p+lo p+1=2^p.length := by
    simpa only [lowBlock,lo,List.length_map] using complement (p.map Prod.fst)
  have id := identity (by positivity : 0 < 2^p.length) sum (q_balance p) (fits_value ok)
  rw [word_eval,id,decoded,Nat.mul_assoc]

structure Domain (n j Q : ℕ) : Prop where
  wide : 3 ≤ j
  odd : Q%2=1
  lower : 2^j-1 ≤ Q
  upperCut : Q+3 ≤ 2^j*(2^j-1)
  eq : n+1 = 2^j*(2^j-1)*Q

theorem forward {n : ℕ} {p : List Pair} {x : Bits} (h : Shape n p x) :
    Domain n p.length (decoded p) := by
  have ho : decoded p%2=1 := by
    rw [decoded,Nat.add_mod,Nat.mul_mod,(radix_size h.big).2,low_odd p h.low,Nat.zero_mul]
  obtain ⟨a,b⟩ := (range_iff p h.big h.low).mp h.rangeOK
  refine ⟨h.big,ho,a,b,?_⟩
  have eq := value_shape h.high
  rw [← h.encoded,canon] at eq
  exact eq

/-! Reconstruct a canonical input, including the case of an empty last block. -/

theorem min_width {n j Q : ℕ} (h : Domain n j Q) : 3*j ≤ n.size := by
  let P := 2^j
  have large : 8 ≤ P := (radix_size h.wide).1
  have c : P*P*P+2 ≤ 2*(P*(P-1)*(P-1)) := by
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show 4 ≤ P by omega)
    rw [hw,show 4+w-1=3+w by omega]
    have e : 2*((4+w)*(3+w)*(3+w)) =
        (4+w)*(4+w)*(4+w)+2+(w^3+8*w^2+18*w+6) := by ring
    omega
  have more : P*(P-1)*(P-1) ≤ n+1 := by
    rw [h.eq]
    exact Nat.mul_le_mul_left _ h.lower
  have small : 2^(3*j) ≤ 2*n := by
    rw [show 3*j=j+j+j by omega,pow_add,pow_add]
    change P*P*P ≤ 2*n
    omega
  have wide := h.wide
  have step : 2^(3*j-1) * 2=2^(3*j) := by
    rw [← pow_succ,show 3*j-1+1=3*j by omega]
  have bound : 3*j-1<n.size := Nat.lt_size.mpr (by omega)
  omega

theorem higher (p : List Pair) (a : ℕ) :
    a <<< (3*p.length) ≤ val (word p a.bits) := by
  let P := 2^p.length
  have pos : 0 < P := by unfold P; positivity
  have w := word_eval p a.bits
  rw [canon] at w
  have exp : P*(1+lowBlock p+P*(mi p+P*a)) =
      P+P*lowBlock p+P*P*mi p+a*(P*P*P) := by ring
  rw [Nat.shiftLeft_eq,show 3*p.length=p.length+p.length+p.length by omega,pow_add,pow_add]
  change a*(P*P*P) ≤ _
  change val (word p a.bits)+1=P*(1+lowBlock p+P*(mi p+P*a)) at w
  omega

theorem normal {n : ℕ} (p : List Pair) (a : ℕ) (wide : 3*p.length ≤ n.size)
    (eq : val (word p a.bits) = n) : n.bits = word p a.bits := by
  apply unique
  · rw [Nat.size_eq_bits_len]
    have m : n.size ≤ (word p a.bits).length := Nat.size_le.mpr (by rw [← eq]; exact small _)
    apply Nat.le_antisymm m
    rw [word_length,Nat.size_eq_bits_len]
    by_cases h : a=0
    · rw [h,Nat.size_zero,Nat.add_zero]
      exact wide
    · have le := higher p a
      rw [eq] at le
      have sl := Nat.size_le_size le
      rw [Nat.size_shiftLeft h] at sl
      omega
  · exact (canon n).trans eq.symm

theorem write_columns {A U j : ℕ} (sa : A<2^j) (su : U<2^j) :
    ∃ p : List Pair, p.length=j ∧ lo p=A ∧ mi p=U := by
  obtain ⟨a,la,va⟩ := pad_bits j A sa
  obtain ⟨u,lu,vu⟩ := pad_bits j U su
  have ha : (a.zip u).map Prod.fst=a := List.map_fst_zip (by omega)
  have hu : (a.zip u).map Prod.snd=u := List.map_snd_zip (by omega)
  have len := congrArg List.length ha
  rw [List.length_map,la] at len
  exact ⟨a.zip u,len,by rw [lo,ha,va],by rw [mi,hu,vu]⟩

theorem has_head (p : List Pair) (odd : lo p%2=1) :
    ∃ d t, p=(true,d)::t := by
  cases p with
  | nil => cases odd
  | cons z t =>
    obtain ⟨a,d⟩ := z
    cases a
    · change (2*lo t+0)%2=1 at odd
      omega
    · exact ⟨d,t,rfl⟩

theorem borrow_choice {A B P : ℕ} (pos : 1≤A) (sa : A<P) (sb : B<P) :
    ∃ U : ℕ, ∃ c : Bool, ∃ X : ℕ, U<P ∧ A+P*c.toNat=1+U+B ∧ X+c.toNat=B := by
  by_cases cut : B+1 ≤ A
  · refine ⟨A-1-B,false,B,by omega,?_,rfl⟩
    rw [Bool.toNat_false,Nat.mul_zero]
    omega
  · refine ⟨A+P-1-B,true,B-1,by omega,?_,?_⟩
    · rw [Bool.toNat_true,Nat.mul_one]
      omega
    · rw [Bool.toNat_true]
      omega

theorem borrow_unique {A B V P U : ℕ} {c d : Bool} (sb : B<P) (sv : V<P)
    (h : A+P*c.toNat=1+U+B) (k : A+P*d.toNat=1+U+V) : B=V ∧ c=d := by
  cases c <;> cases d <;> simp at * <;> omega

theorem reverse {n j Q : ℕ} (domain : Domain n j Q) :
    ∃ p x, Shape n p x ∧ p.length=j ∧ decoded p=Q := by
  let P := 2^j
  let A := Q%P
  let B := Q/P
  have wide := domain.wide
  have large : 8 ≤ P := (radix_size wide).1
  have pos : 0 < P := by omega
  have even : 2 ∣ P := Nat.dvd_of_mod_eq_zero (radix_size wide).2
  have sa : A < P := Nat.mod_lt _ pos
  have odd : A%2=1 := (Nat.mod_mod_of_dvd Q even).trans domain.odd
  have sb : B < P := by
    have bound : Q+3 ≤ P*(P-1) := domain.upperCut
    have mono : P*(P-1) ≤ P*P := Nat.mul_le_mul_left P (by omega)
    exact (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  obtain ⟨U,c,X,su,hc,hx⟩ := borrow_choice (by omega : 1≤A) sa sb
  obtain ⟨p,hj,ha,hu⟩ := write_columns (j:=j) sa su
  have hv := hi_lt p
  have debtVal := q_balance p
  rw [hj] at hv
  rw [hj,ha,hu] at debtVal
  obtain ⟨hb,hd⟩ := borrow_unique sb hv hc debtVal
  have q : decoded p=Q := by
    rw [decoded,hj,ha,← hb]
    exact Nat.mod_add_div _ _
  have head := has_head p (by rw [ha]; exact odd)
  have big : 3 ≤ p.length := hj.symm ▸ wide
  have gateOK := (range_iff p big head).mpr (by
    rw [q,hj]
    exact ⟨domain.lower,domain.upperCut⟩)
  have fit : Fits (fields p).2.debt (fields p).1 X.bits := by
    apply fits_of_value
    change X+(fields p).2.debt.toNat=hi p
    rw [← hd,← hb,hx]
  have eval : val (word p X.bits)=n := by
    have a := value_shape fit
    rw [hj,q,← domain.eq] at a
    exact Nat.succ.inj a
  have enc := normal p X (by rw [hj]; exact min_width domain) eval
  exact ⟨p,X.bits,⟨head,big,enc,gateOK,fit⟩,hj,q⟩

theorem exact_domain (n j Q : ℕ) :
    (∃ p x, Shape n p x ∧ p.length=j ∧ decoded p=Q) ↔ Domain n j Q := by
  constructor
  · rintro ⟨p,x,sh,rfl,rfl⟩
    exact forward sh
  · exact reverse

/-! Read the four output tracks as mathematical words. No cost-free
observation of the final stack is available to the finite machine. -/

def rails : Bits → ℕ × ℕ × ℕ × ℕ
  | a::b::u::v::w =>
    let r := rails w
    (2*r.1+a.toNat,2*r.2.1+b.toNat,2*r.2.2.1+u.toNat,2*r.2.2.2+v.toNat)
  | _ => (0,0,0,0)

def fourth : Bool → List Tri → ℕ
  | _,[] => 0
  | c,r::rs => 2*fourth (debt c r) rs + (upper c r).toNat

theorem unroll (rs : List Tri) (c : Bool) :
    rails (quad c rs) =
      (val (rs.map Prod.fst),sec rs,val (rs.map (fun z => z.2.2)),fourth c rs) := by
  induction rs generalizing c with
  | nil => rfl
  | cons r t ih =>
    rw [quad,rails,ih]
    rfl

theorem last_track {c : Bool} {rs : List Tri} {x : Bits} (h : Fits c rs x) :
    fourth c rs = val x := by
  induction h with
  | done => rfl
  | bit _ ih => rw [fourth,ih,val]
  | pad zero _ ih =>
    rw [fourth,ih,← zero]
    rfl

theorem first_third (p : List Pair) (f : Flags) :
    (compute f p).1.map Prod.fst = p.map Prod.fst ∧
    (compute f p).1.map (fun r => r.2.2) = p.map Prod.snd := by
  induction p generalizing f with
  | nil => exact ⟨rfl,rfl⟩
  | cons r p ih =>
    obtain ⟨a,u⟩ := r
    obtain ⟨ha,hu⟩ := ih (update f a u)
    exact ⟨congrArg (List.cons a) ha,congrArg (List.cons u) hu⟩

theorem delivered {n : ℕ} {p : List Pair} {x : Bits} (shape : Shape n p x) :
    rails (frame p).reverse = (lo p,hi p,mi p,val x) := by
  have cols : (fields p).1.map Prod.fst = p.map Prod.fst ∧
      (fields p).1.map (fun r => r.2.2) = p.map Prod.snd := first_third _ _
  rw [frame,List.reverse_reverse,unroll,cols.1,cols.2,last_track shape.high]
  rfl

def dataQ (b : Bits) : ℕ :=
  let r := rails b.reverse
  r.1 + 2^(b.length/4)*r.2.1

theorem decoded_frame {n : ℕ} {p : List Pair} {x : Bits} (shape : Shape n p x) :
    dataQ (frame p) = decoded p := by
  unfold dataQ
  rw [delivered shape,frame_length,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  rfl

theorem read_domain {n : ℕ} {p : List Pair} {x : Bits} (shape : Shape n p x) :
    Domain n ((frame p).length/4) (dataQ (frame p)) := by
  rw [decoded_frame shape,frame_length,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  exact forward shape

/-! Two integer guards are automatic on this family. These are signed
congruence exclusions, not assertions that every factor has such a sign. -/

def NoSmall (A Y : ℕ) : Prop :=
  ∀ d : ℕ, 1 < d → d*d ≤ Y → ¬(A ∣ d-1 ∨ A ∣ d+1)

theorem noSmall_of_lt {A Y : ℕ} (lt : Y < (A-1)*(A-1)) : NoSmall A Y := by
  intro d big small sign
  have bound : A-1 ≤ d := by
    rcases sign with l | r
    · have h := Nat.le_of_dvd (by omega : 0 < d-1) l
      omega
    · have h := Nat.le_of_dvd (by omega : 0 < d+1) r
      omega
  exact (Nat.not_le_of_lt lt) ((Nat.mul_le_mul bound bound).trans small)

theorem guards {n j Q : ℕ} (dom : Domain n j Q) :
    NoSmall (2^j) (2^j-1) ∧ NoSmall (2^j*(2^j-1)) n := by
  let A := 2^j*(2^j-1)
  have big := (radix_size dom.wide).1
  constructor
  · apply noSmall_of_lt
    have h := Nat.mul_lt_mul_of_pos_left
      (show 1<2^j-1 by omega) (show 0<2^j-1 by omega)
    rw [Nat.mul_one] at h
    exact h
  · apply noSmall_of_lt
    have bound : Q+3 ≤ A := dom.upperCut
    have eq : n+1=A*Q := dom.eq
    have left := Nat.mul_le_mul_left A bound
    rw [show A*(Q+3)=A*Q+3*A by ring] at left
    have cut : (A-1)*(A-1)+2*A=A*A+1 := by
      obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show 1 ≤ A by omega)
      rw [hw,show 1+w-1=w by omega]
      ring
    change n < (A-1)*(A-1)
    omega

theorem exact_two_part {n j Q : ℕ} (dom : Domain n j Q) :
    2^j ∣ n+1 ∧ ¬2^(j+1) ∣ n+1 ∧
      (2^j-1)*(2^j-1) ≤ (2^j-1)*Q := by
  have h := radix_size dom.wide
  have odd : (2^j-1)%2=1 := by omega
  rw [dom.eq,Nat.mul_assoc]
  refine ⟨Nat.dvd_mul_right _ _,?_,Nat.mul_le_mul_left _ dom.lower⟩
  rw [pow_succ,Nat.mul_dvd_mul_iff_left (by omega : 0 < 2^j)]
  intro div
  have eq := Nat.mod_eq_zero_of_dvd div
  rw [Nat.mul_mod,odd,dom.odd] at eq
  exact absurd eq (by decide)

/-- The same pair of program counters works for every integer width.
The frame and its decoding are proved, not postulated as a free input. -/
theorem routed {k : ℕ} (K : Code k) :
    ∃ h : ℕ, ∃ P : Code h,
      (∀ n j Q, Domain n j Q → ∃ B : Bits, B.length=4*j ∧ dataQ B=Q ∧
        ∀ (g : Bool) (y : Bits) (u : ℕ),
          run h P g n y u = evolve K g (u-fee n j) 0 [] y [] B []) ∧
      (∀ n, (¬∃ j Q, Domain n j Q) →
        ∃ d, 1 ≤ d ∧ d ≤ 9*n.size+7 ∧ ∀ (g : Bool) (y : Bits) (u : ℕ),
          run h P g n y u =
            if d ≤ u then (if g && !y.isEmpty then none else some (false,[])) else none) := by
  obtain ⟨h,P,runP⟩ := program K
  refine ⟨h,P,?_,?_⟩
  · intro n j Q dom
    obtain ⟨p,x,sh,rfl,rfl⟩ := reverse dom
    exact ⟨frame p,frame_length _,decoded_frame sh,(runP n).1 p x sh⟩
  · intro n miss
    apply (runP n).2
    rintro ⟨p,x,sh⟩
    exact miss ⟨p.length,decoded p,forward sh⟩

end BitRace.Replay.ProbeCold.Arithmetic
