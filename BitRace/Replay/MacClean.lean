import BitRace.GuardedRace

/-! End-around carries give a normalized result in two sweeps,
including at the zero residue. Rotation preserves a canonical
representative and is the identity after N positions. -/
namespace BitRace.PowerClass.Shift.Cyclic.Output
variable {B N D s y : ℕ}

def correction (D s : ℕ) := if s%D+1=D then 1 else s/D

theorem normalize (big : 2 ≤ D) (small : s < 2*(D-1)) :
    (s%D+correction D s)%D = s%(D-1) := by
  unfold correction
  by_cases le : s < D
  · rw [Nat.div_eq_of_lt le,Nat.mod_eq_of_lt le]
    split
    next last =>
      rw [last,Nat.mod_self]
      exact (Nat.mod_eq_zero_of_dvd (by rw [show s=D-1 by omega])).symm
    next other =>
      rw [add_zero,Nat.mod_eq_of_lt le,Nat.mod_eq_of_lt (by omega : s < D-1)]
  have r : s%D=s-D := (Nat.mod_eq_sub_mod (by omega : D ≤ s)).trans
    (Nat.mod_eq_of_lt (by omega))
  have q : s/D=1 := by
    have pos := (Nat.le_div_iff_mul_le (by omega : 0<D)).mpr (by omega : 1*D ≤ s)
    have lim := (Nat.div_lt_iff_lt_mul (by omega : 0<D)).mpr (by omega : s < 2*D)
    omega
  rw [r,q,ite_eq_right (by omega),Nat.mod_eq_of_lt (by omega : s-D+1<D),
    Nat.mod_eq_sub_mod (by omega : D-1 ≤ s),Nat.mod_eq_of_lt (by omega : s-(D-1)<D-1)]
  omega

theorem high (hb : 0 < B) (_len : 0 < N) : B^N ≡ 1 [MOD B^N-1] := by
  exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow N B hb)).mpr (dvd_refl _)).symm

theorem rotated (hb : 0 < B) (len : 0 < N) (small : y < B^N-1) :
    (top B N y+B*y)%B^N < B^N-1 := by
  let Z := (top B N y+B*y)%B^N
  have bound : Z<B^N := Nat.mod_lt _ (by positivity)
  by_contra! bad
  have eq : Z=B^N-1 := by unfold Z at *;omega
  have cycle : Z ≡ B*y [MOD B^N-1] := roll hb len (by omega)
  rw [eq] at cycle
  have e : B^N*y ≡ 0 [MOD B^N-1] := by
    have q := (cycle.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))).mul_left (B^(N-1))
    rwa [← mul_assoc,← pow_succ,Nat.sub_add_cancel len,mul_zero] at q
  have no := ((high hb len).mul_right y).symm.trans e
  rw [one_mul] at no
  have zero : y=0 := no.eq_of_lt_of_lt small (by omega)
  unfold Z top at eq
  rw [zero,Nat.zero_div,Nat.zero_mod,mul_zero,add_zero,Nat.zero_mod] at eq
  omega

end BitRace.PowerClass.Shift.Cyclic.Output


/-! Two final in-place sweeps leave X and Y unchanged and the
normalized result in the third track. Restore the marker, too. -/
namespace BitRace.PowerClass.Shift.Cyclic.Output
open EF.Criterion EF.Criterion.MulDigit EF.Criterion.Sweep Replay
variable {K N x y t : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

def wipe (c : Digit K) (m : Bool) : Reg K := ⟨.prepare,0,c,0,0,0,m,true⟩

def again (q : Reg K) := wipe (if q.agree then digit K 1 else q.carry) true

def back (q : Reg K) : State K := .enter false (again q)

abbrev Tail (K : ℕ) (S : Type) := State K ⊕ (State K ⊕ S)

def clean (e : Cell K ≃ Column (span K)) (L : S → Cmd S) (s : S) :
    Tail K S → Cmd (Tail K S) :=
  Frame.Watch.table (act (gate e)) (fun q => .inl (back q))
    (Frame.Watch.table (act (gate e)) (fun _ => s) L)

def nextClean (c : Digit K) : Tail K S := .inl (.enter false (wipe c false))

theorem carry_step (e : Cell K ≃ Column (span K)) (x y : ℕ)
    (c : Digit K) (m : Bool) (ys : y < (2^K)^N) (ts : t < (2^K)^N)
    (len : 2 ≤ N) :
    let r := walk (gate e) (wipe c m) (strip e N x y t 0)
    let D := (2^K)^N
    r.2 = strip e N x y ((t+c.val)%D) m.toNat ∧
      r.1.carry.val=(t+c.val)/D ∧ (r.1.agree=true ↔ (t+c.val)%D+1=D) := by
  let q := wipe c m
  obtain ⟨write,_,_,cr,ok⟩ := pass e q N x y t 0
  have row : emit q y=y := by simp [emit,q,wipe]
  have sum : total q y t=t+c.val := by simp [total,q,wipe,add_comm]
  have flag : send q 0=m.toNat := by simp [send,q,wipe]
  have ml : m.toNat < 2^N := (Bool.toNat_lt m).trans_le
    (Nat.le_self_pow (by omega) _)
  rw [row,sum,flag,← chop e N x y (t+c.val) m.toNat,Nat.mod_eq_of_lt ys,
    Nat.mod_eq_of_lt ml] at write
  rw [sum,Nat.div_eq_of_lt ts,Nat.div_eq_of_lt ys,mul_zero,add_zero,add_zero] at cr
  rw [sum,show q.agree=true from rfl,eq_self,true_and] at ok
  exact ⟨write,cr,ok⟩

theorem cleaned (e : Cell K ≃ Column (span K)) {L : S → Cmd S} {s : S}
    (c : Digit K) (hk : 0<K) (len : 2 ≤ N) (ys : y < (2^K)^N) (ts : t < (2^K)^N)
    (r : Runs L s u (stack (strip e N x y ((t+c.val)%((2^K)^N-1)) 1) a) b tree) :
    Runs (clean e L s) (nextClean c) u (stack (strip e N x y t 0) a) b
      (timed (2*cost (span K) N) tree) := by
  let D := (2^K)^N
  have nb : 2 ≤ 2^K := (show 2^1 ≤ 2^K from Nat.pow_le_pow_right (by decide) hk)
  have grow : 2^K < D := by
    simpa only [D,pow_one] using (Nat.pow_lt_pow_right nb (by omega : 1<N))
  have hD : 2≤D := by omega
  have high : t+c.val < 2*(D-1) := by have := c.isLt;omega
  let q := (walk (gate e) (wipe c false) (strip e N x y t 0)).1
  let k := if q.agree then digit K 1 else q.carry
  obtain ⟨out,carry,ok⟩ := carry_step e x y c false ys ts len
  have digit' : k.val=correction D (t+c.val) := by
    unfold k correction
    have agree : q.agree=true ↔ (t+c.val)%D+1=D := ok
    by_cases hit : q.agree=true
    · rw [ite_eq_left hit,ite_eq_left (agree.mp hit)]
      exact Nat.mod_eq_of_lt nb
    · rw [ite_eq_right hit,ite_eq_right (mt agree.mpr hit)]
      exact carry
  let low := (t+c.val)%D
  have fit : low < D := Nat.mod_lt _ (by omega)
  obtain ⟨out',_,_⟩ := carry_step e x y k true ys fit len
  have clean' : (low+k.val)%D=(t+c.val)%(D-1) := by
    rw [digit',normalize hD high]
  have first : Runs (Frame.Watch.table (act (gate e)) (fun _ => s) L) (.inl (back q)) u
      (stack (strip e N x y low 0) a) b (timed (cost (span K) N) tree) := by
    have go := Frame.Watch.execute (gate e) (fun _ => s) (L:=L) (wipe k true)
      (strip e N x y low 0) (u:=u) (a:=a) (b:=b) (tree:=tree)
    rw [length_strip] at go
    apply go
    rw [out',clean',Bool.toNat_true]
    exact r
  let mid := Frame.Watch.table (act (gate e)) (fun _ => s) L
  have go := Frame.Watch.execute (gate e) (fun p => Sum.inl (back p) : Reg K → State K ⊕ S)
    (L:=mid) (wipe c false) (strip e N x y t 0) (u:=u) (a:=a) (b:=b)
    (tree:=timed (cost (span K) N) tree)
  rw [length_strip] at go
  rw [two_mul,timed_add]
  apply go
  rw [out,Bool.toNat_false]
  exact first

end BitRace.PowerClass.Shift.Cyclic.Output
