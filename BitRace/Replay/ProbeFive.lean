import BitRace.Replay.ProbeArithmetic

/-!
A product of the paid cold parser with the streaming tag for the fixed
trace 3.  Only an existing op1 edge may change the tag. The two labels
are ordinary addresses of one arbitrary kernel, not answers to primality.
Generation keeps all secondary bits. Verification first checks the whole
32-bit word for 3, including a charged EOF. Both labels see the same
four-track stack; no replay of n or implicit stack read is allowed.

The other arithmetic, the full fallback and the costs of both tails are
not part of this prefix. The rejecting halt outside the integer shape is
only the local probe response. The mathematical meaning of the tag is
separate from TraceFive, where two trace equations force the tag.
-/

namespace BitRace.Replay.ProbeCold.Five

open Arithmetic

/-! Four leading states, ten active suffix states and a dead suffix. -/

abbrev Tag := Fin 4 ⊕ Option (Fin 5 × Bool)
def seed : Tag := .inl 0
def dead : Tag := .inr none
def live (r : Fin 5) (t : Bool) : Tag := .inr (some (r,t))

def updateTag : Tag → Bool → Tag
  | .inl r,true => .inl ⟨(r.val+1)%4,Nat.mod_lt _ (by decide)⟩
  | .inl r,false => if r.val=3 then live 2 false else dead
  | .inr none,_ => dead
  | .inr (some (r,t)),d =>
    live ⟨3*(r.val+d.toNat)%5,Nat.mod_lt _ (by decide)⟩ (!t)

def finishTag : Tag → Bool
  | .inr (some (r,t)) =>
    if t then (r.val==1 || r.val==4) else (r.val==2 || r.val==3)
  | _ => false

def testAt : Bool → ℕ → Prop
  | false,r => r=2 ∨ r=3
  | true,r => r=1 ∨ r=4

def key (n j : ℕ) : Bool := decide (j%4=3 ∧ (n%5=2 ∨ n%5=3))

theorem half (t : Bool) (n : ℕ) :
    testAt (!t) (n%5) ↔ testAt t ((2*n)%5) := by
  rw [Nat.mul_mod]
  have cases5 : n%5=0 ∨ n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
  cases t with
  | false =>
    change (n%5=1 ∨ n%5=4) ↔ (2%5*(n%5)%5=2 ∨ 2%5*(n%5)%5=3)
    rcases cases5 with h|h|h|h|h <;> rw [h] <;> decide
  | true =>
    change (n%5=2 ∨ n%5=3) ↔ (2%5*(n%5)%5=1 ∨ 2%5*(n%5)%5=4)
    rcases cases5 with h|h|h|h|h <;> rw [h] <;> decide

theorem rotated (r d m : ℕ) :
    (2 * (3*(r+d)%5 + m))%5 = (r + (2*m+d))%5 := by
  calc
    _ = (2 * (3*(r+d)+m))%5 := by rw [Nat.mul_mod,Nat.mod_add_mod,← Nat.mul_mod]
    _ = ((r+(2*m+d)) + 5*(r+d))%5 := by
      rw [show 2 * (3*(r+d)+m) = (r+(2*m+d)) + 5*(r+d) by omega]
    _ = _ := Nat.add_mul_mod_self_left _ _ _

theorem suffix (x : Bits) (r : Fin 5) (t : Bool) :
    finishTag (x.foldl updateTag (live r t)) = true ↔ testAt t ((r.val+val x)%5) := by
  induction x generalizing r t with
  | nil =>
    cases t <;> simp [finishTag,live,val,testAt,Nat.mod_eq_of_lt r.isLt]
  | cons d ds ih =>
    change finishTag (ds.foldl updateTag
      (live ⟨3*(r.val+d.toNat)%5,Nat.mod_lt _ (by decide)⟩ (!t))) = true ↔ _
    rw [ih,half,val]
    exact iff_of_eq (congrArg (testAt t) (rotated r.val d.toNat (val ds)))

theorem skipped (x : Bits) : x.foldl updateTag dead = dead := by
  induction x with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem leadingTag (j : ℕ) :
    (List.replicate j true).foldl updateTag seed = .inl ⟨j%4,Nat.mod_lt _ (by decide)⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ',List.foldl_append,ih]
    change (Sum.inl ⟨(j%4+1)%4,Nat.mod_lt _ (by decide)⟩ : Tag) = _
    apply congrArg (fun r : Fin 4 => (Sum.inl r : Tag))
    exact Fin.ext (Nat.mod_add_mod j 4 1)

theorem power (j : ℕ) (h : j%4=3) : 2^j%5=3 := by
  have loop : (2:ℕ)^(4*(j/4))%5=1 := by
    rewrite [Nat.pow_mul,Nat.pow_mod,show (2:ℕ)^4%5=1 by decide,one_pow]
    decide
  rewrite [← Nat.mod_add_div j 4,h,pow_add,Nat.mul_mod,loop]
  decide

theorem prefixed (j : ℕ) (x : Bits) (h : j%4=3) :
    val (List.replicate j true ++ false::x)%5 = (2+val x)%5 := by
  have head : (val (List.replicate j true)+1)%5=3 := by rw [ones,power j h]
  have low : val (List.replicate j true)%5=2 := by omega
  have scale : (2^j*2)%5=1 := by rw [Nat.mul_mod,power j h]
  rw [append_val,List.length_replicate,val,Bool.toNat_false,Nat.add_zero,
    ← Nat.mul_assoc,Nat.add_mod,low,Nat.mul_mod (2^j*2),scale,Nat.one_mul,
    Nat.mod_mod,Nat.add_mod_mod]

theorem tag_key {n : ℕ} {p : List Pair} {x : Bits} (hs : Shape n p x) :
    finishTag (n.bits.foldl updateTag seed) = key n p.length := by
  have splitBits : ∃ w : Bits, n.bits = List.replicate p.length true ++ false::w := by
    obtain ⟨d,t,ht⟩ := hs.low
    rw [hs.encoded,ht]
    exact ⟨inverted (t.map Prod.fst) ++ (d::(t.map Prod.snd ++ x)),rfl⟩
  obtain ⟨w,hw⟩ := splitBits
  rewrite [Bool.eq_iff_iff,key,decide_eq_true_eq,hw,List.foldl_append,leadingTag,List.foldl_cons]
  change finishTag (w.foldl updateTag (if p.length%4=3 then live 2 false else dead)) = true ↔ _
  by_cases h : p.length%4=3
  · have hn : n%5=(2+val w)%5 := by
      calc
        _ = val n.bits%5 := by rw [canon]
        _ = _ := by rw [hw,prefixed _ _ h]
    rewrite [ite_eq_left h,suffix,hn,and_iff_right h]
    rfl
  · rw [ite_eq_right h,skipped]
    exact iff_of_false (by decide) (fun m => h m.1)

/-! The ordinary program counters for the two kernels and 32-bit field. -/

abbrev Field := Bool × Bool × Fin 33
abbrev Place (k : ℕ) := (State × Tag) ⊕ (Unit ⊕ (Field ⊕ Fin (k+1)))

variable {k h : ℕ}

def halt : Place k := .inr (.inl ())
def atField (q ok : Bool) (i : Fin 33) : Place k := .inr (.inr (.inl (q,ok,i)))
def tailPc (i : Fin (k+1)) : Place k := .inr (.inr (.inr i))
def initial : Place k := .inl (.inl (.scan 0),seed)

theorem finite_slots (k : ℕ) :
    Fintype.card (Place k) = Fintype.card State * 15 + (133+(k+1)) := by
  simp only [Place,Tag,Field,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_unit]
  omega

theorem reserve (k : ℕ) :
    ∃ h : ℕ, ∃ e : Place k ≃ Fin (h+1), e initial = 0 := by
  classical
  let h := Fintype.card (Place k) - 1
  have hp : 0 < Fintype.card (Place k) :=
    Fintype.card_pos_iff.mpr ⟨halt⟩
  let e : Place k ≃ Fin (h+1) := Fintype.equivFinOfCardEq (by unfold h; omega)
  exact ⟨h,e.trans (Equiv.swap (e initial) 0),by simp⟩

def targetBit (i : ℕ) : Bool := decide (30 ≤ i)

def token : ℕ → Bits
  | 0 => []
  | i+1 => targetBit i :: token i

theorem token_three :
    token 32 = [true,true] ++ List.replicate 30 false ∧
      (token 32).length = 32 ∧ val (token 32) = 3 := by decide

def feed (z : Tag) : Option Bool → Tag
  | none => z
  | some d => updateTag z d

def afterOp (z : Tag) (x : Bits) : Op → Tag
  | .read _ => feed z x.head?
  | _ => z

theorem pending (z : Tag) (x a b : Bits) (op : Op) :
    (move x a b op).2.1.foldl updateTag (afterOp z x op) = x.foldl updateTag z := by
  cases op <;> cases x <;> rfl

variable (check : Bool) (go : Bool → Fin (k+1))

def locate (z : Tag) : Site → Place k
  | .inl s => .inl (s,z)
  | .inr false => halt
  | .inr true =>
    if check then atField (finishTag z) true 32 else tailPc (go (finishTag z))

def fieldJump (q ok : Bool) : Fin 33 → Option Bool → Place k
  | ⟨0,_⟩,none => if ok then tailPc (go q) else halt
  | ⟨i+1,hi⟩,some b =>
      atField q (ok && (b == targetBit i)) ⟨i,Nat.lt_trans (Nat.lt_succ_self _) hi⟩
  | _,_ => halt

variable (e : Place k ≃ Fin (h+1)) (K : Code k)

def lifted (z : Tag) : Op → Instr h
  | .read f => (1,false,fun d => e (locate check go (feed z d) (f d)))
  | op => raw (fun s => e (locate check go z s)) op

theorem same_opcode (z : Tag) (op : Op) :
    (lifted check go e z op).1 = (raw (fun s => e (locate check go z s)) op).1 ∧
    (lifted check go e z op).2.1 = (raw (fun s => e (locate check go z s)) op).2.1 := by
  cases op <;> exact ⟨rfl,rfl⟩

def instruction : Place k → Instr h
  | .inl (s,z) => lifted check go e z (issue s)
  | .inr (.inl _) => (0,false,fun _ => e halt)
  | .inr (.inr (.inl (q,ok,i))) => (2,false,fun d => e (fieldJump go q ok i d))
  | .inr (.inr (.inr i)) => ((K i).1,(K i).2.1,fun d => e (tailPc ((K i).2.2 d)))

def code : Code h := fun i => instruction check go e K (e.symm i)

theorem fetch_at (s : Place k) :
    code check go e K (e s) = instruction check go e K s := by simp [code]

theorem kernel (g : Bool) (u : ℕ) (i : Fin (k+1)) (x y a b o : Bits) :
    evolve (code check go e K) g u (e (tailPc i)) x y a b o =
      evolve K g u i x y a b o := by
  induction u generalizing i x y a b o with
  | zero => rfl
  | succ u ih =>
    have op : code check go e K (e (tailPc i)) =
        ((K i).1,(K i).2.1,fun d => e (tailPc ((K i).2.2 d))) :=
      fetch_at check go e K (tailPc i)
    rw [step,step K,op]
    generalize K i = ins
    rcases ins with ⟨⟨v,hv⟩,bit,j⟩
    have splitOp : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 := by omega
    rcases splitOp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ih]

def observe (g : Bool) (y : Bits) (u : ℕ) (z : Tag) (v : View) :=
  evolve (code check go e K) g u (e (locate check go z v.1)) v.2.1 y v.2.2.1 v.2.2.2 []

theorem forward_op (g : Bool) (y : Bits) (u : ℕ) (z : Tag)
    (s : State) (x a b : Bits) :
    observe check go e K g y u z (.inl s,x,a,b) =
    observe check go e K g y (u-1) (afterOp z x (issue s)) (move x a b (issue s)) := by
  cases u with
  | zero => rfl
  | succ u =>
    have op : code check go e K (e (locate check go z (.inl s))) =
        lifted check go e z (issue s) := fetch_at check go e K (.inl (s,z))
    change evolve (code check go e K) g (u+1) (e (locate check go z (.inl s))) x y a b [] = _
    rewrite [step,op]
    cases issue s <;> rfl

/-- The original path carries over step for step even when the primary
input ends early. No secondary input is touched and no new bit is read. -/
theorem follow {t : ℕ} {v w : View} (path : Path t v w) (z : Tag) :
    ∃ z' : Tag, w.2.1.foldl updateTag z' = v.2.1.foldl updateTag z ∧
      ∀ (g : Bool) (y : Bits) (u : ℕ),
        observe check go e K g y u z v = observe check go e K g y (u-t) z' w := by
  induction path generalizing z with
  | stay => exact ⟨z,rfl,fun _ _ _ => rfl⟩
  | @go s x a b w t _ ih =>
    obtain ⟨z',rem,eq⟩ := ih (afterOp z x (issue s))
    refine ⟨z',rem.trans (pending z x a b (issue s)),?_⟩
    intro g y u
    rw [forward_op,eq,Nat.sub_sub,Nat.add_comm 1 t]

theorem reject (g : Bool) (u : ℕ) (x y a b : Bits) :
    evolve (code check go e K) g u (e halt) x y a b [] =
      if 1 ≤ u then (if g && !y.isEmpty then none else some (false,[])) else none := by
  cases u with
  | zero => rfl
  | succ u =>
    rewrite [step,fetch_at,ite_eq_left (show 1 ≤ u+1 by omega)]
    rfl

theorem outside {n : ℕ} (entry : e initial = 0) (miss : ¬∃ j Q, Domain n j Q) :
    ∃ d, 1 ≤ d ∧ d ≤ 9*n.size+7 ∧ ∀ (check g : Bool) (y : Bits) (u : ℕ),
      run h (code check go e K) g n y u =
        if d ≤ u then (if g && !y.isEmpty then none else some (false,[])) else none := by
  have bad : ¬∃ p x, Shape n p x := by
    rintro ⟨p,x,hs⟩
    exact miss ⟨_,_,forward hs⟩
  obtain ⟨t,x,a,b,le,path⟩ := (classify n).resolve_left bad
  refine ⟨t+1,by omega,by omega,?_⟩
  intro check g y u
  obtain ⟨z',_,eq⟩ := follow check go e K path seed
  rw [start_eq,← entry]
  change observe check go e K g y u seed (start,n.bits,[],[]) = _
  rw [eq]
  change evolve (code check go e K) g (u-t) (e halt) x y a b [] = _
  rw [reject]
  by_cases paid : t+1 ≤ u
  · rw [ite_eq_left (show 1 ≤ u-t by omega),ite_eq_left paid]
  · rw [ite_eq_right (show ¬ 1 ≤ u-t by omega),ite_eq_right paid]

/-! A static verifier preamble. The queried length is exactly
min 32 y.length + 1; the local rejecting op0 is an extra step. -/

def reads (i : ℕ) (y : Bits) := min i y.length + 1

def noField (u : ℕ) : Option (Bool × Bits) :=
  if 1 ≤ u then some (false,[]) else none

theorem read_field (q ok : Bool) (i : Fin 33) (u : ℕ) (y b : Bits) :
    evolve (code true go e K) false u (e (atField q ok i)) [] y [] b [] =
    evolve (code true go e K) false (u-1)
      (e (fieldJump go q ok i y.head?)) [] y.tail [] b [] := by
  cases u with
  | zero => rfl
  | succ u => rewrite [step,fetch_at]; rfl

theorem fail_field (u : ℕ) (y b : Bits) :
    evolve (code true go e K) false u (e halt) [] y [] b [] = noField u := by
  rewrite [reject]
  rfl

theorem parse (q : Bool) (i : ℕ) (hi : i<33) (ok : Bool) (u : ℕ) (y b : Bits) :
    evolve (code true go e K) false u (e (atField q ok ⟨i,hi⟩)) [] y [] b [] =
      if ok=true ∧ y=token i then
        evolve K false (u-reads i y) (go q) [] [] [] b []
      else noField (u-reads i y) := by
  induction i generalizing ok u y with
  | zero =>
    rw [read_field]
    cases y with
    | nil =>
      cases ok with
      | false => exact fail_field go e K _ [] b
      | true => exact kernel true go e K false _ (go q) [] [] [] b []
    | cons d ys =>
      rw [ite_eq_right (show ¬ (ok=true ∧ d::ys=token 0) by simp [token])]
      rw [show reads 0 (d::ys) = 1 by simp [reads]]
      exact fail_field go e K _ ys b
  | succ i ih =>
    rw [read_field]
    cases y with
    | nil =>
      rw [ite_eq_right (show ¬ (ok=true ∧ []=token (i+1)) by simp [token])]
      rw [show reads (i+1) [] = 1 by simp [reads]]
      exact fail_field go e K _ [] b
    | cons d ys =>
      have lt : i<33 := Nat.lt_trans (Nat.lt_succ_self _) hi
      change evolve (code true go e K) false (u-1)
        (e (atField q (ok && (d == targetBit i)) ⟨i,lt⟩)) [] ys [] b [] = _
      have clock : u-1-reads i ys = u-reads (i+1) (d::ys) := by
        simp only [reads,List.length_cons]
        omega
      rewrite [ih lt,clock]
      simp only [token,List.cons.injEq,Bool.and_eq_true,beq_iff_eq,and_assoc]

variable {n : ℕ} {p : List Pair} {x : Bits}

theorem prepared_tag (entry : e initial = 0) (hs : Shape n p x) (g : Bool)
    (y : Bits) (u : ℕ) :
    run h (code check go e K) g n y u =
      evolve (code check go e K) g (u-fee n p.length)
        (e (if check then atField (key n p.length) true 32 else tailPc (go (key n p.length))))
        [] y [] (frame p) [] := by
  obtain ⟨z',eq,runEq⟩ := follow check go e K (prepared hs) seed
  have tag : finishTag z' = key n p.length :=
    (congrArg finishTag (show z' = n.bits.foldl updateTag seed from eq)).trans (tag_key hs)
  rw [start_eq,← entry]
  change observe check go e K g y u seed (start,n.bits,[],[]) = _
  rw [runEq]
  change evolve (code check go e K) g (u-fee n p.length)
    (e (if check then atField (finishTag z') true 32 else tailPc (go (finishTag z'))))
    [] y [] (frame p) [] = _
  rw [tag]

theorem generation (entry : e initial = 0) (hs : Shape n p x)
    (z : Bits) (u : ℕ) :
    run h (code false go e K) true n z u =
      evolve K true (u-fee n p.length) (go (key n p.length)) [] z [] (frame p) [] := by
  rw [prepared_tag _ _ _ _ entry hs]
  exact kernel false go e K true _ _ [] z [] (frame p) []

theorem verification (entry : e initial = 0) (hs : Shape n p x)
    (y : Bits) (u : ℕ) :
    run h (code true go e K) false n y u =
      if y=token 32 then
        evolve K false (u-(fee n p.length+33)) (go (key n p.length)) [] [] [] (frame p) []
      else noField (u-(fee n p.length+reads 32 y)) := by
  rw [prepared_tag _ _ _ _ entry hs]
  change evolve (code true go e K) false (u-fee n p.length)
    (e (atField (key n p.length) true ⟨32,by decide⟩)) [] y [] (frame p) [] = _
  rw [parse go e K _ 32 (by decide)]
  by_cases hy : y=token 32
  · subst y
    rewrite [ite_eq_left (And.intro rfl rfl),ite_eq_left rfl,Nat.sub_sub,reads,token_three.2.1]
    rfl
  · rw [ite_eq_right (show ¬ (true=true ∧ y=token 32) from fun f => hy f.2),
      ite_eq_right hy,Nat.sub_sub]

theorem bad_token (entry : e initial = 0) (hs : Shape n p x)
    (y : Bits) (bad : y≠token 32) (u : ℕ) :
    run h (code true go e K) false n y u =
      if fee n p.length + min 32 y.length + 2 ≤ u then some (false,[]) else none := by
  rw [verification go e K entry hs,ite_eq_right bad,noField,reads]
  by_cases paid : fee n p.length+min 32 y.length+2≤u
  · rw [ite_eq_left (show 1≤u-(fee n p.length+(min 32 y.length+1)) by omega),
      ite_eq_left paid]
  · rw [ite_eq_right (show ¬ 1≤u-(fee n p.length+(min 32 y.length+1)) by omega),
      ite_eq_right paid]

def prefixFee (g : Bool) (n j : ℕ) := fee n j + if g then 0 else 33

def untouched (g : Bool) (z : Bits) : Bits := if g then z else []

theorem valid_word (entry : e initial = 0) (hs : Shape n p x)
    (g : Bool) (z : Bits) (u : ℕ) :
    run h (code (!g) go e K) g n (if g then z else token 32) u =
      evolve K g (u-prefixFee g n p.length) (go (key n p.length))
        [] (untouched g z) [] (frame p) [] := by
  cases g with
  | false =>
    have eq := verification go e K entry hs (token 32) u
    rw [ite_eq_left rfl] at eq
    exact eq
  | true => exact generation go e K entry hs z u

/-- The adjacent first halt test holds for either entry, including when
the fallback consumes a different number of instructions or diverges. -/
theorem adjacent (entry : e initial = 0) (hs : Shape n p x)
    (g : Bool) (z : Bits) (d : ℕ) (out : Bool × Bits) :
    (run h (code (!g) go e K) g n (if g then z else token 32)
        (prefixFee g n p.length+d) = some out ∧
      run h (code (!g) go e K) g n (if g then z else token 32)
        (prefixFee g n p.length+d-1) = none) ↔
    (evolve K g d (go (key n p.length)) [] (untouched g z) [] (frame p) [] = some out ∧
      evolve K g (d-1) (go (key n p.length)) [] (untouched g z) [] (frame p) [] = none) := by
  rw [valid_word go e K entry hs,valid_word go e K entry hs,
    show prefixFee g n p.length+d-prefixFee g n p.length=d by omega,
    show prefixFee g n p.length+d-1-prefixFee g n p.length=d-1 by omega]

/-- Sending both tags to the old entry gives the original parser and
kernel for every fuel, with exactly the fixed field cost on verification. -/
theorem same_tail {h₀ : ℕ} (e₀ : Slots k ≃ Fin (h₀+1))
    (old : e₀ (pc k start)=0) (entry : e initial=0) (hs : Shape n p x)
    (g : Bool) (z : Bits) (u : ℕ) :
    run h (code (!g) (fun _ => 0) e K) g n (if g then z else token 32) u =
    run h₀ (linked e₀ K) g n (untouched g z) (u-(if g then 0 else 33)) := by
  rw [valid_word _ _ _ entry hs,handoff e₀ K old hs,Nat.sub_sub,
    Nat.add_comm (if g then 0 else 33),prefixFee]

theorem programs (go : Bool → Fin (k+1)) (K : Code k) :
    ∃ h : ℕ, ∃ T : Bool → Code h,
      (∀ n j Q, Domain n j Q → ∃ B : Bits, B.length=4*j ∧ dataQ B=Q ∧
        ∀ (g : Bool) (z : Bits) (u : ℕ),
          run h (T g) g n (if g then z else token 32) u =
            evolve K g (u-prefixFee g n j) (go (key n j)) [] (untouched g z) [] B []) ∧
      (∀ n, (¬∃ j Q, Domain n j Q) → ∃ d, 1 ≤ d ∧ d ≤ 9*n.size+7 ∧
        ∀ (g : Bool) (y : Bits) (u : ℕ),
          run h (T g) g n y u =
            if d ≤ u then (if g && !y.isEmpty then none else some (false,[])) else none) := by
  obtain ⟨h,e,entry⟩ := reserve k
  refine ⟨h,fun g => code (!g) go e K,?_,?_⟩
  · intro n j Q dom
    obtain ⟨p,x,sh,rfl,rfl⟩ := Arithmetic.reverse dom
    exact ⟨frame p,frame_length _,decoded_frame sh,valid_word go e K entry sh⟩
  · intro n miss
    obtain ⟨d,lo,hi,eq⟩ := outside go e K entry miss
    exact ⟨d,lo,hi,fun g => eq (!g) g⟩

end BitRace.Replay.ProbeCold.Five
