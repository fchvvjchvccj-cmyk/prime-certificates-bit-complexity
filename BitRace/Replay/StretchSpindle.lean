import BitRace.Replay.StretchRotor

/-! One column translation implements a whole Montgomery iteration.
The product congruence is proved by a conserved quantity: the running
accumulator plus the still unused high part of x times y. -/
namespace BitRace.PowerClass.Stretch.Sparse.Wheel
open Slide
variable {K N i x y z n t m : ℕ}

def gain (K n d y t : ℕ) := (correction K n (t+d*y)).val

def red (K n d y t : ℕ) := (t+d*y+gain K n d y t*n)/2^K

def digit (K x i : ℕ) := low K (x/(2^K)^i)

def trail (K n x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => red K n (digit K x i).val y (trail K n x y i)

theorem bounded (K x y i : ℕ) (pos : 0<n) : trail K n x y i < y+n := by
  induction i with
  | zero => rw [trail];omega
  | succ i ih =>
    let a := (digit K x i).val
    let d := gain K n a y (trail K n x y i)
    have da : (a+1)*y ≤ 2^K*y := Nat.mul_le_mul_right _ (digit K x i).isLt
    have dd : (d+1)*n ≤ 2^K*n := Nat.mul_le_mul_right _
      (correction K n (trail K n x y i+a*y)).isLt
    rw [trail,red,Nat.div_lt_iff_lt_mul (by positivity),mul_comm (y+n),mul_add]
    rw [Nat.succ_mul] at da dd
    change trail K n x y i + a*y+d*n < _
    omega

theorem red_exact (K d y t : ℕ) (odd : Odd n) :
    2^K*red K n d y t = t+d*y+gain K n d y t*n :=
  Nat.mul_div_cancel' (cancels odd K _)

theorem preservation (K x y i : ℕ) (odd : Odd n) :
    (2^K)^i*(trail K n x y i+x/(2^K)^i*y) ≡ x*y [MOD n] := by
  induction i with
  | zero => simp [trail,Nat.ModEq]
  | succ i ih =>
    let a := (digit K x i).val
    let g := gain K n a y (trail K n x y i)
    have split : a+2^K*(x/(2^K)^(i+1))=x/(2^K)^i := by
      rw [pow_succ,← Nat.div_div_eq_div_mul]
      exact Nat.mod_add_div _ _
    rw [trail, pow_succ (2^K) i, mul_assoc ((2^K)^i), mul_add (2^K), red_exact _ _ _ _ odd]
    rw [← pow_succ (2^K) i]
    have eq : (2^K)^i*(trail K n x y i + a*y + g*n + 2^K*(x/(2^K)^(i+1)*y)) =
        (2^K)^i*(trail K n x y i + x/(2^K)^i*y) + ((2^K)^i*g)*n := by
      have co := congrArg (fun s => (2^K)^i*(s*y)) split
      linarith only [co]
    rw [eq]
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_right] using ih

theorem product (odd : Odd n) (fit : x<(2^K)^N) (y : ℕ) :
    (trail K n x y N : ZMod n) =
      Mont.times (((2^K)^N : ℕ) : ZMod n)⁻¹ x y := by
  let R := (2^K)^N
  have prime : R.Coprime n := ((Nat.coprime_two_left.mpr odd).pow_left K).pow_left N
  have unit : (R : ZMod n)*(R : ZMod n)⁻¹=1 := ZMod.coe_mul_inv_eq_one _ prime
  have eq := preservation K x y N odd
  rw [Nat.div_eq_of_lt fit,zero_mul,add_zero] at eq
  have linked := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
  rw [Nat.cast_mul,Nat.cast_mul] at linked
  unfold Mont.times
  rw [← linked,mul_right_comm,unit,one_mul]

end BitRace.PowerClass.Stretch.Sparse.Wheel

namespace BitRace.PowerClass.Stretch.Sparse.Wheel
open Slide
variable {K N i x y z n t u : ℕ} {sq : Bool}

def candidate (K x i : ℕ) : Block K :=
  if i=0 then 0 else digit K x i

theorem selected (target : u = if sq then x else y) (K i z n t : ℕ) :
    choose sq (start (candidate K x i)) (col K x y z n t (2^i)) =
      (digit K x i,correction K n (t+(digit K x i).val*u)) := by
  have h : (if bit (2^i) then low K x else candidate K x i) = digit K x i := by
    cases i with
    | zero => simp [bit,digit]
    | succ i =>
      rw [ite_eq_right (show ¬bit (2^(i+1))=true from by
        simp [bit,pow_succ]),candidate,ite_eq_right (by omega)]
  have d : (if sq then low K x else low K y) = low K u := by
    rw [target]
    cases sq <;> rfl
  simp only [choose,start,col,d]
  let picked := if bit (2^i) then low K x else candidate K x i
  change (picked,correction K (low K n).val ((low K t).val+picked.val*(low K u).val))=_
  rw [show picked = digit K x i from h]
  simp [correction,low,ZMod.natCast_mod]

def slate (e : Wire K) (N x y z n u i : ℕ) :=
  rows e N x y z n (trail K n x u i) (2^i)

theorem running (e : Wire K) (target : u = if sq then x else y)
    (hn : 0<n) (pad : 2*n ≤ (2^K)^N) (small : u<n) (live : i<N) (z : ℕ) :
    let v := flow (rule sq e) (start (candidate K x i)) (slate e N x y z n u i)
    v.2 = slate e N x y z n u (i+1) ∧ (v.1.flag=true ↔ i+1=N) ∧
      (i+1<N → v.1.next=candidate K x (i+1)) := by
  have cap := bounded K x u i hn
  obtain ⟨eq,h,nh⟩ := sweep (N:=N) e target (selected target K i z n (trail K n x u i))
    (by omega) (by omega) (by omega) (Nat.pow_lt_pow_right (by decide) live)
  simp only [start,Fin.val_zero,Bool.toNat_false,zero_add,refill,Option.map_none,
    Option.toList_none,List.nil_append,← pow_succ' 2] at eq h nh
  simp only [slate,start]
  refine ⟨eq,?_,?_⟩
  · rw [← Bool.toNat_eq_one,h]
    rcases (Nat.succ_le_of_lt live).eq_or_lt with done|more
    · rw [show i+1=N from done,Nat.div_self (by positivity)]
      simp
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) more)]
      simp [more.ne]
  · intro more
    rw [nh,chosen _ more,candidate,ite_eq_right (by omega)]
    rfl

theorem overflow (e : Wire K) (N x y z n t : ℕ) :
    rows e N x y z n t (2^N) = rows e N x y z n t 0 := by
  induction N generalizing x y z n t with
  | zero => rfl
  | succ N ih =>
    rw [rows,rows,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),ih]
    simp [col,bit]

end BitRace.PowerClass.Stretch.Sparse.Wheel

/-! Connect every Montgomery digit pass to the next one. The single
exit flag comes from the selector overflowing the most significant
block, not from a bound on the input length in the finite controller. -/
namespace BitRace.PowerClass.Stretch.Sparse.Wheel
open Replay

abbrev Address (K : ℕ) := Slide.PC (State K) (5*K+1)

variable {K N x y z n u : ℕ} {e : Wire K} {sq : Bool} {S : Type}

def link (entry : Address K → S) (exit : S) (q : State K) : S :=
  if q.flag then exit else entry (.start (start q.next))

def table (e : Wire K) (sq : Bool) (C : S → Cmd S) (exit : S) :
    Address K ⊕ S → Cmd (Address K ⊕ S)
  | .inl pc => Slide.code (rule sq e) Sum.inl (link Sum.inl (.inr exit)) pc
  | .inr s => embed Sum.inr (C s)

variable {C : S → Cmd S} {entry : Address K → S} {exit : S}
  {w p b : Bits} {tree : Tree}

theorem loop (h : Slide.Linked C (rule sq e) entry (link entry exit))
    (target : u = if sq then x else y) (hn : 0<n) (pad : 2*n ≤ (2^K)^N)
    (small : u<n) {i j : ℕ} (live : 0<j) (time : i+j=N)
    (out : Runs C exit w (stack (slate e N x y z n u N) p) b tree) :
    Runs C (entry (.start (start (candidate K x i)))) w
      (stack (slate e N x y z n u i) p) b (timed (j*Mont.cycle K N) tree) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    let src := slate e N x y z n u i
    let dest := slate e N x y z n u (i+1)
    let v := Slide.flow (rule sq e) (start (candidate K x i)) src
    obtain ⟨eq,done,next⟩ := running e target hn pad small (by omega : i<N) z
    have state : Slide.flow (rule sq e) (start (candidate K x i)) src=(v.1,dest) :=
      Prod.ext rfl eq
    have finish : Runs C (link entry exit v.1) w (stack dest p) b
        (timed (j*Mont.cycle K N) tree) := by
      by_cases last : j=0
      · have hit : v.1.flag=true := done.mpr (by omega)
        rw [link,ite_eq_left hit,last,Nat.zero_mul]
        unfold dest
        rw [show i+1=N by omega]
        exact out
      · have miss : ¬ v.1.flag=true := mt done.mp (by omega)
        have forward : v.1.next=candidate K x (i+1) := next (by omega)
        rw [link,ite_eq_right miss,forward]
        exact ih (by omega) (by omega)
    have width : src.length=N := len e _ _ _ _ _ _ _
    have stage := Slide.stage h src dest state ((show dest.length=N from len e _ _ _ _ _ _ _).trans width.symm) finish
    rw [width,← timed_add,add_comm (Mont.cycle K N),← Nat.succ_mul] at stage
    exact stage

theorem kernel (h : Slide.Linked C (rule sq e) entry (link entry exit))
    (target : u = if sq then x else y) (hn : 0<n) (pad : 2*n ≤ (2^K)^N)
    (small : u<n) (size : 0<N)
    (out : Runs C exit w (stack (rows e N x y z n (trail K n x u N) 0) p) b tree) :
    Runs C (entry (.start (start 0))) w (stack (rows e N x y z n 0 1) p) b
      (timed (N*Mont.cycle K N) tree) := by
  apply loop (i:=0) h target hn pad small size (Nat.zero_add _)
  rw [slate,overflow]
  exact out

theorem finite (K : ℕ) [Fintype S] : Nonempty (Fintype (Address K ⊕ S)) :=
  ⟨inferInstance⟩

theorem standalone (e : Wire K) (target : u = if sq then x else y)
    (hn : 0<n) (pad : 2*n ≤ (2^K)^N) (small : u<n) (size : 0<N)
    (out : Runs C exit w (stack (rows e N x y z n (trail K n x u N) 0) p) b tree) :
    Runs (table e sq C exit) (.inl (.start (start 0))) w
      (stack (rows e N x y z n 0 1) p) b (timed (N*Mont.cycle K N) tree) :=
  kernel (entry:=Sum.inl) (exit:=.inr exit) (fun _ => rfl) target hn pad small size
    (relocate (L:=table e sq C exit) Sum.inr (fun _ => rfl) out)

end BitRace.PowerClass.Stretch.Sparse.Wheel
