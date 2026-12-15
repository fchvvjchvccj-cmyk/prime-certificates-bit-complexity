import BitRace.Replay.StretchSlide

/-! Non-destructive Montgomery multiplication over a moving selector.
The five lanes are x,y,scratch,n,acc. The selector is the only further
bit. Every operand and scratch digit is reproduced in its old position,
so x need not be reloaded after a product. A selected bit prefetches
the next digit, and only a single row of output is delayed. The square mode
reuses the first operand as the second without duplicating its lane. -/
namespace BitRace.PowerClass.Stretch.Sparse.Wheel
open Slide

abbrev Lane (K : ℕ) := Block K × Block K × Block K × Block K × Block K × Bool
abbrev Wire (K : ℕ) := Lane K ≃ Column (5*K+1)
abbrev Box (K : ℕ) := Block K × Block K × Block K × Block K × Bool

def columns (m : ℕ) : Column m ≃ (Fin m → Bool) where
  toFun v i := v.val[i.val]'(by rw [v.property];exact i.isLt)
  invFun u := ⟨List.ofFn u,List.length_ofFn⟩
  left_inv := by
    rintro ⟨xs,rfl⟩
    exact Subtype.ext List.ofFn_getElem
  right_inv := by
    intro u
    funext i
    simp

theorem wire (K : ℕ) : Nonempty (Wire K) := by
  let _ : Fintype (Column (5*K+1)) := (List.finite_length_eq Bool (5*K+1)).fintype
  apply Fintype.card_eq.mp
  have h := Fintype.card_congr (columns (5*K+1))
  change Fintype.card (Column (5*K+1)) = Fintype.card (Fin (5*K+1) → Bool) at h
  rw [h,Fintype.card_fun]
  simp only [Lane,Block,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  rw [pow_succ,mul_comm 5 K,pow_mul]
  ring

variable {K N i x y z n t m : ℕ}

def bit (s : ℕ) := decide (s%2=1)

def col (K x y z n t m : ℕ) : Lane K :=
  (low K x,low K y,low K z,low K n,low K t,bit m)

def rows (e : Wire K) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (Column (5*K+1))
  | 0, _, _, _, _, _, _ => []
  | l+1, x, y, z, n, t, m => e (col K x y z n t m) ::
    rows e l (x/2^K) (y/2^K) (z/2^K) (n/2^K) (t/2^K) (m/2)

theorem len (e : Wire K) (N x y z n t m : ℕ) :
    (rows e N x y z n t m).length=N := by
  induction N generalizing x y z n t m with
  | zero => rfl
  | succ N ih => rw [rows,List.length_cons,ih]

def spy (K : ℕ) : ℕ → ℕ → ℕ → Block K → Block K
  | 0, _, _, old => old
  | j+1, x, m, old => spy K j (x/2^K) (m/2) (if bit m then low K x else old)

theorem dark (K N x : ℕ) (old : Block K) : spy K N x 0 old = old := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih => rw [spy];exact ih _

theorem chosen (old : Block K) (hi : i<N) :
    spy K N x (2^i) old = low K (x/(2^K)^i) := by
  induction i generalizing N x old with
  | zero =>
    cases N with
    | zero => omega
    | succ N => rw [pow_zero,pow_zero,Nat.div_one,spy];exact dark K N _ _
  | succ i ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [spy, pow_succ 2, Nat.mul_div_cancel _ (by decide : 0<2),
        ih _ (by omega),Nat.div_div_eq_div_mul,pow_succ' (2^K)]

def correction (K n v : ℕ) : Block K :=
  ⟨(-(v : ZMod (2^K)) * (n : ZMod (2^K))⁻¹).val,ZMod.val_lt _⟩

theorem cancels (odd : Odd n) (K v : ℕ) :
    2^K ∣ v + (correction K n v).val*n := by
  have nz : n.Coprime (2^K) := (Nat.coprime_two_right.mpr odd).pow_right K
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add,Nat.cast_mul,correction,ZMod.natCast_zmod_val]
  rw [mul_assoc,mul_comm _ (n : ZMod (2^K)),ZMod.coe_mul_inv_eq_one _ nz]
  simp

structure State (K : ℕ) where
  factor : Block K
  gain : Block K
  carry : Fin (2*2^K)
  flag : Bool
  next : Block K
  box : Option (Box K)

instance : Fintype (State K) :=
  Fintype.ofEquiv (Block K × Block K × Fin (2*2^K) × Bool × Block K × Option (Box K))
    ⟨fun (a,b,c,d,e,f) => ⟨a,b,c,d,e,f⟩, fun s => (s.factor,s.gain,s.carry,s.flag,s.next,s.box),
      fun _ => rfl, fun _ => rfl⟩

def start (x : Block K) : State K := ⟨x,0,0,false,0,none⟩

def choose (sq : Bool) (q : State K) (c : Lane K) : Block K × Block K :=
  let (x,y,_,n,t,m) := c
  match q.box with
  | none =>
    let a := if m then x else q.factor
    (a,correction K n.val (t.val + a.val*(if sq then x else y).val))
  | some _ => (q.factor,q.gain)

def refill (e : Wire K) (box : Option (Box K)) (v : ℕ) : Option (Column (5*K+1)) :=
  box.map fun row =>
    let (x,y,z,n,b) := row
    e (x,y,z,n,low K v,b)

def mass (K c t a y g n : ℕ) := c+t%2^K+a*(y%2^K)+g*(n%2^K)

def consume (sq : Bool) (q : State K) (c : Lane K) : State K × ℕ :=
  let (x,y,z,n,t,m) := c
  let (a,g) := choose sq q c
  let v := q.carry.val+t.val+a.val*(if sq then x else y).val+g.val*n.val
  (⟨a,g,⟨v/2^K%(2*2^K),Nat.mod_lt _ (by positivity)⟩,m,
      if q.flag then x else q.next,some (x,y,z,n,q.flag)⟩,v)

def rule (sq : Bool) (e : Wire K) : Rule (State K) (5*K+1) where
  step q c :=
    let w := consume sq q (e.symm c)
    (w.1,refill e q.box w.2)
  final q := refill e q.box q.carry.val

theorem carry_ok (K c t a y g n : ℕ)
    (cc : c < 2*2^K) (aa : a < 2^K) (gg : g < 2^K) :
    mass K c t a y g n / 2^K < 2*2^K := by
  have lt := Nat.mod_lt t (by positivity : 0<2^K)
  have sy := Nat.mod_lt y (by positivity : 0<2^K)
  have sn := Nat.mod_lt n (by positivity : 0<2^K)
  have h : 2^K-1+1=2^K := Nat.sub_add_cancel (show 0<2^K by positivity)
  have ma := Nat.mul_le_mul (show a ≤ 2^K-1 by omega) (show y%2^K ≤ 2^K-1 by omega)
  have mg := Nat.mul_le_mul (show g ≤ 2^K-1 by omega) (show n%2^K ≤ 2^K-1 by omega)
  have eq := congrArg (fun b => b*b) h
  rw [Nat.div_lt_iff_lt_mul (by positivity),mass]
  nlinarith only [cc,lt,h,ma,mg,eq,show 0<2^K by positivity]

theorem peel (K c t a y g n : ℕ) :
    let v := mass K c t a y g n
    let L := c+t+a*y+g*n
    (low K v = low K L) ∧ v/2^K+t/2^K+a*(y/2^K)+g*(n/2^K)=L/2^K := by
  have eq : c+t+a*y+g*n = mass K c t a y g n + 2^K*(t/2^K+a*(y/2^K)+g*(n/2^K)) := by
    unfold mass
    linarith only [Nat.mod_add_div t (2^K),congrArg (a * ·) (Nat.mod_add_div y (2^K)),
      congrArg (g * ·) (Nat.mod_add_div n (2^K))]
  dsimp only
  rw [eq,Nat.add_mul_div_left _ _ (by positivity)]
  exact ⟨Fin.ext (Nat.add_mul_mod_self_left _ _ _).symm,by ac_rfl⟩

end BitRace.PowerClass.Stretch.Sparse.Wheel

/-! The scan invariant includes the next multiplier digit, the final
bit of the moving selector, the one-column output buffer and the
truncated carry. It does not require the scratch lane to be zero. -/
namespace BitRace.PowerClass.Stretch.Sparse.Wheel
open Slide
variable {K N x y z n t m u : ℕ} {sq : Bool} {q : State K} {a g : Block K}

theorem bit_inc (b : Bool) (m : ℕ) :
    bit (b.toNat+2*m)=b ∧ (b.toNat+2*m)/2=m := by
  cases b with
  | false =>
    refine ⟨decide_eq_false ?_,?_⟩
    · change ¬(0+2*m)%2=1
      omega
    · change (0+2*m)/2=m
      omega
  | true =>
    refine ⟨decide_eq_true ?_,?_⟩
    · change (1+2*m)%2=1
      omega
    · change (1+2*m)/2=m
      omega

theorem bit_lift (m : ℕ) : (bit m).toNat+2*(m/2)=m := by
  by_cases h : m%2=1 <;> simp [bit,h] <;> omega

theorem spy_advance (K x m N : ℕ) (b : Bool) (old : Block K) :
    spy K (N+1) x (b.toNat+2*m) old =
      spy K N (x/2^K) m (if b then low K x else old) := by
  rw [spy,(bit_inc b m).1,(bit_inc b m).2]

theorem tick (e : Wire K) (target : u = if sq then x else y)
    (choice : choose sq q (col K x y z n t m) = (a,g)) :
    let w := consume sq q (col K x y z n t m)
    let s := q.carry.val+t+a.val*u+g.val*n
    let mask := q.flag.toNat+2*m
    (rule sq e).step q (e (col K x y z n t m)) = (w.1,refill e q.box s) ∧
    (∀ c, choose sq w.1 c=(a,g)) ∧
    w.1.carry.val+t/2^K+a.val*(u/2^K)+g.val*(n/2^K)=s/2^K ∧
    w.1.flag.toNat+2*(m/2)=m ∧
    w.1.next=(if q.flag then low K x else q.next) ∧
    (∀ v, refill e w.1.box v = some (e (col K x y z n v mask))) := by
  let v := mass K q.carry.val t a.val u g.val n
  have fit : v / 2^K < 2*2^K :=
    carry_ok K q.carry.val t a.val u g.val n q.carry.isLt a.isLt g.isLt
  have h := peel K q.carry.val t a.val u g.val n
  have pick : choose sq q (low K x,low K y,low K z,low K n,low K t,bit m) = (a,g) := choice
  have digit_eq : (if sq then low K x else low K y) = low K u := by
    rw [target]
    cases sq <;> rfl
  dsimp only
  simp only [rule,Equiv.symm_apply_apply,consume,col,pick,digit_eq]
  refine ⟨?_,?_,?_,bit_lift m,trivial,?_⟩
  · change (_,refill e q.box v)=_
    have eq : low K v=low K (q.carry.val+t+a.val*u+g.val*n) := h.1
    rw [refill,refill,eq]
  · rintro ⟨_,_,_,_,_,_⟩
    rfl
  · change v/2^K%(2*2^K)+_+_+_=_
    rw [Nat.mod_eq_of_lt fit]
    exact h.2
  · intro u
    rw [(bit_inc q.flag m).1]
    rfl

theorem divide_tail {b a j : ℕ} (pos : 0<b) (fits : a < b^(j+1)) :
    a/b < b^j := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [← pow_succ])

theorem sweep (e : Wire K) (target : u = if sq then x else y)
    (choice : choose sq q (col K x y z n t m) = (a,g))
    (hy : u < (2^K)^N) (hn : n < (2^K)^N)
    (ht : t < (2^K)^N) (hm : m < 2^N) :
    let v := flow (rule sq e) q (rows e N x y z n t m)
    let s := q.carry.val+t+a.val*u+g.val*n
    let mask := q.flag.toNat+2*m
    v.2 = (refill e q.box s).toList ++ rows e N x y z n (s/2^K) mask ∧
    v.1.flag.toNat = mask / 2^N ∧ v.1.next = spy K N x mask q.next := by
  induction N generalizing x y z n t m q u with
  | zero =>
    simp only [pow_zero] at hy hn ht hm
    simp [rows,flow,rule,spy,show u=0 by omega,show t=0 by omega,show n=0 by omega,
      show m=0 by omega]
  | succ N ih =>
    let w := consume sq q (col K x y z n t m)
    obtain ⟨head,pick,carry,shift,next,buffer⟩ := tick e target choice
    have target' : u/2^K = if sq then x/2^K else y/2^K := by
      rw [target]
      cases sq <;> rfl
    obtain ⟨tail,flag,advance⟩ := ih (x:=x/2^K) (y:=y/2^K) (z:=z/2^K) (q:=w.1) target' (pick _)
      (divide_tail (by positivity) hy) (divide_tail (by positivity) hn)
      (divide_tail (by positivity) ht) (divide_tail (by decide) hm)
    rw [show w.1.carry.val+_+_+_=_ from carry] at tail
    rw [show w.1.flag.toNat+2*(m/2)=m from shift] at tail flag advance
    rw [show w.1.next=_ from next] at advance
    dsimp only
    rw [rows,flow,head]
    change (_ ++ (flow (rule sq e) w.1 _).2 = _) ∧ _ ∧ _
    refine ⟨?_,?_,?_⟩
    · rw [tail,show refill e w.1.box _ = _ from buffer _,rows,(bit_inc q.flag m).2]
      rfl
    · rw [pow_succ' 2,← Nat.div_div_eq_div_mul,(bit_inc q.flag m).2]
      exact flag
    · rw [spy_advance]
      exact advance

end BitRace.PowerClass.Stretch.Sparse.Wheel
