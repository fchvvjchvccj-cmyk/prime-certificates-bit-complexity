import BitRace.Replay.CycData

/-! Arithmetic of cyclic high-limb rotation and of the
unpropagated end-around carry. -/
namespace BitRace.PowerClass.Shift.Cyclic
variable {B N d t y z : ℕ}

theorem roll (hp : 0 < B) (len : 0 < N) (small : y < B^N) :
    (y/B^(N-1)%B+B*y)%B^N ≡ B*y [MOD B^N-1] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero len.ne'
  rw [pow_succ' B] at small
  rw [Nat.succ_sub_one,pow_succ' B]
  let u := y/B^k
  let v := y%B^k
  have hi : u < B := (Nat.div_lt_iff_lt_mul (by positivity)).mpr small
  have lo : v < B^k := Nat.mod_lt _ (by positivity)
  have add : v+B^k*u=y := Nat.mod_add_div _ _
  have cut : u+B*v < B*B^k := by
    have a := Nat.mul_le_mul_left B lo
    rw [Nat.mul_succ] at a
    omega
  have eq : u+B*y = u+B*v+(B*B^k)*u := by
    conv_lhs => rw [← add]
    ring
  rw [Nat.mod_eq_of_lt hi,eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cut]
  have exact' : B*y = (u+B*v)+(B*B^k-1)*u := by
    have a := congrArg (fun v => v*u) (Nat.sub_add_cancel
      (show 1 ≤ B*B^k from Nat.succ_le_of_lt (by positivity)))
    simp only [add_mul,one_mul] at a
    omega
  rw [exact']
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by
    rw [Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _)

theorem turn (hp : 0 < d) (t : ℕ) : t%d + t/d ≡ t [MOD d-1] := by
  have e : t = t%d+t/d+(d-1)*(t/d) := by
    have a := congrArg (fun v => v*(t/d)) (Nat.sub_add_cancel (show 1 ≤ d from hp))
    simp only [add_mul,one_mul] at a
    have r := Nat.mod_add_div t d
    omega
  have q := (Nat.ModEq.refl (t%d+t/d)).add (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_right (d-1) (t/d)))
  rw [add_zero,← e] at q
  exact q.symm

theorem positive (t d : ℕ) (hi : 0<t) : 0 < t%d + t/d := by
  by_contra! no
  have a := Nat.mod_add_div t d
  have zero := Nat.eq_zero_of_le_zero no
  obtain ⟨u,v⟩ := Nat.add_eq_zero_iff.mp zero
  rw [u,v,mul_zero,zero_add] at a
  exact hi.ne a

theorem close (hd : 2 ≤ d) (pos : 0 < t) (range' : t < 2*(d-1)) :
    t%d+1=d ↔ t ≡ 0 [MOD d-1] := by
  rw [Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    by_cases le : t < d
    · rw [Nat.mod_eq_of_lt le] at h
      rw [show t=d-1 by omega]
    have r := Nat.mod_le (t-d) d
    rw [Nat.mod_eq_sub_mod (by omega : d ≤ t)] at h
    omega
  · rintro ⟨u,eq⟩
    have one : u=1 := by
      by_cases hz : u=0
      · rw [hz,mul_zero] at eq
        omega
      by_contra ne
      have huge := Nat.mul_le_mul_left (d-1) (show 2 ≤ u by omega)
      rw [← eq,mul_comm] at huge
      exact range'.not_ge huge
    rw [eq,one,mul_one,Nat.mod_eq_of_lt (by omega : d-1 < d)]
    omega

end BitRace.PowerClass.Shift.Cyclic


/-! Finite-control round transitions. No unbounded parameter
appears in the command table or in its initial state. -/
namespace BitRace.PowerClass.Shift.Cyclic
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep BitRace.Machines
variable {K N : ℕ}

def boot (K : ℕ) : Reg K := ⟨.prepare,0,0,0,0,0,false,true⟩
def finalReg (c : Digit K) : Reg K := ⟨.settle,0,c,0,0,0,false,true⟩
def active (last : Bool) (u c d : Digit K) : Reg K :=
  ⟨if last then .last else .body,u,c,d,0,0,false,true⟩

def next (q : Reg K) : Reg K :=
  if q.phase=.last then finalReg q.carry else active q.mark q.pick q.carry q.high

abbrev State (K : ℕ) := PC (Reg K) (span K)
def exit (q : Reg K) : UniformPair.Cmd (State K) :=
  if q.phase=.settle then .stop q.agree else .putB false (.check false (next q))

def code (e : Cell K ≃ Column (span K)) := program (gate e) exit

theorem proceed (e : Cell K ≃ Column (span K)) (q : Reg K) {v : Bool}
    {u a b : Bits} {t : ℕ} (running : q.phase ≠ .settle)
    (later : Trace (code e) v (.enter false (next q)) u a b t 0) :
    Trace (code e) v (.done q) u a b t 0 :=
  MulDigit.same_instruction (by
    simp only [code,program,duplex,exit,ite_eq_right running,push];rfl) later

def fee (K N : ℕ) := (N+2)*cost (span K) N + 1

theorem price (K N : ℕ) : fee K N = (N+2)*((12*K+8)*N+4)+1 := by
  unfold fee cost span
  ring

end BitRace.PowerClass.Shift.Cyclic


/-! Reading a bounded array gives the precise outgoing carry,
the new accumulator and the outgoing selector bit. -/
namespace BitRace.PowerClass.Shift.Cyclic
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep BitRace.Machines
variable {K N i x y t m : ℕ}

def work (K N i x y : ℕ) (c : Digit K) : Reg K :=
  active (decide (i+1=N)) (digit K (x/(2^K)^i)) c (digit K (y/(2^K)^(N-1)))

theorem collapsed (e : Cell K ≃ Column (span K)) (N x y t m : ℕ) :
    strip e N x y t m = strip e N x (y%(2^K)^N) (t%(2^K)^N) m := by
  conv_lhs => rw [← chop e N x y t m]
  conv_rhs => rw [← chop e N x (y%(2^K)^N) (t%(2^K)^N) m]
  rw [Nat.mod_mod,Nat.mod_mod]

theorem after_mark (low : i < N) :
    (2*2^i) / 2^N % 2 = 1 ↔ i+1=N := by
  rw [← pow_succ']
  rcases (show i+1 ≤ N from low).eq_or_lt with e|l
  · rw [e,Nat.div_self (by positivity)]
    exact iff_of_true rfl rfl
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) l)]
    omega

theorem bounded (e : Cell K ≃ Column (span K)) (q : Reg K) (x m : ℕ)
    (ys : y < (2^K)^N) (ts : t < (2^K)^N) (mark : q.mark=false) :
    let v := walk (gate e) q (strip e N x y t m)
    let D := (2^K)^N
    v.2 = strip e N x (emit q y%D) (total q y t%D) (2*m) ∧
    v.1.phase=q.phase ∧ (v.1.mark=true ↔ (2*m) / 2^N % 2 = 1) ∧
    v.1.carry.val = total q y t/D := by
  obtain ⟨cols,ph,flag,carry,_⟩ := pass e q N x y t m
  rw [Nat.div_eq_of_lt ts,Nat.div_eq_of_lt ys,mul_zero,add_zero,add_zero] at carry
  rw [send,mark,Bool.toNat_false,zero_add] at cols flag
  exact ⟨cols.trans (collapsed e _ _ _ _ _),ph,flag,carry⟩

theorem following (e : Cell K ≃ Column (span K)) (q : Reg K) (x y t : ℕ)
    (lo : i<N) (phase : q.phase ≠ .last) (mark : q.mark=false) :
    let r := (walk (gate e) q (strip e N x y t (2^i))).1
    next r = work K N i x (emit q y%(2^K)^N) r.carry := by
  obtain ⟨_,ph,flag,_,_⟩ := pass e q N x y t (2^i)
  obtain ⟨_,found,last⟩ := scanned e q N x y t (2^i)
  rw [send,mark,Bool.toNat_false,zero_add,after_mark lo] at flag
  have sel := found i lo rfl
  have hi := last (by omega)
  have trim : top (2^K) N (emit q y) = top (2^K) N (emit q y%(2^K)^N) := by
    unfold top
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,← pow_succ,
      Nat.sub_add_cancel (by omega : 1≤N),Nat.mod_mod]
  dsimp only
  rw [next,ite_eq_right (show _ ≠ Phase.last from fun h => phase (ph.symm.trans h)),work]
  rw [Bool.eq_iff_iff.mpr (flag.trans decide_eq_true_iff.symm)]
  congr 1
  · exact Fin.ext sel
  · exact Fin.ext (hi.trans trim)

end BitRace.PowerClass.Shift.Cyclic
