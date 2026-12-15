import RaceCreditLoad

/-! 每条内部记录依次读标记、倍数和次高位，处理低位后回到相同的记录入口。 -/
namespace BitRace.OrbitEnd.Credit
open PlusTrace.Turn.History (frame)

variable {d k : ℕ} (e : State d ≃ Fin (k+1))

theorem header (c : Bool) (x a b : Bits) (t u : Bool) (f : ℕ) :
    loop (program e) c (f+(t && u).toNat+4) (loc e .start) x [] a (false::t::u::b) [] =
    loop (program e) c f (loc e (.mark t)) x [] (t::(List.replicate (t && u).toNat false++a)) b [] := by
  let z := f+(t && u).toNat
  rw [loop_step]
  simp only [program,loc,Equiv.symm_apply_apply]
  change loop (program e) c (z+3) (loc e .label) x [] a (t::u::b) [] = _
  rw [loop_step]
  simp only [program,loc,Equiv.symm_apply_apply]
  change loop (program e) c (z+2) (loc e (.high t)) x [] a (u::b) [] = _
  rw [loop_step]
  simp only [program,loc,Equiv.symm_apply_apply]
  change loop (program e) c (z+1) (if t && u then loc e .extra else loc e (.put t))
    x [] a b [] = _
  cases h : t && u with
  | false =>
    rw [ite_eq_right (by decide : ¬ false=true),show z=f from by simp [z,h],loop_step]
    simp only [program,loc,Equiv.symm_apply_apply]
    rfl
  | true =>
    rw [ite_eq_left rfl,show z=f+1 by simp [z,h],loop_step]
    simp only [program,loc,Equiv.symm_apply_apply]
    change loop (program e) c (f+1) (loc e (.put true)) x [] (false::a) b [] = _
    rw [loop_step]
    simp only [program,loc,Equiv.symm_apply_apply]
    have ht := (Bool.and_eq_true _ _ |>.mp h).1
    subst t
    rfl

theorem push (c : Bool) (x a b : Bits) (v : Packet) (hv : 1<v.h) (f : ℕ) :
    loop (program e) c (f+fee v) (loc e .start) x [] a (record v++b) [] =
    loop (program e) c f (loc e .start) x [] (tape [v]++a) b [] := by
  have hk : 0<v.bits := by
    unfold Packet.bits
    have := Nat.lt_size.mpr (show 2^1≤v.h by omega)
    omega
  have ht : f+fee v=f+(3*(lower v).length+1)+(v.twice && high v).toNat+4 := by
    rw [length,fee]
    change f+(3*v.bits+2+v.bonus.toNat)=f+(3*(v.bits-1)+1)+v.bonus.toNat+4
    omega
  rw [ht,record,List.cons_append,List.cons_append,List.cons_append,header,body]
  have hs : List.replicate v.bits v.twice=List.replicate (lower v).length v.twice++[v.twice] := by
    rw [length,←List.replicate_one,←List.replicate_add,Nat.sub_add_cancel hk]
  simp only [tape,List.flatMap_cons,List.flatMap_nil,List.append_nil,hs,List.append_assoc]
  rfl

def cost (L : List Packet) := (L.map fee).sum

theorem load (c : Bool) (x a b : Bits) (L : List Packet) (ok : ∀ v ∈ L, 1<v.h) (f : ℕ) :
    loop (program e) c (f+cost L) (loc e .start) x [] a (source L++b) [] =
    loop (program e) c f (loc e .start) x [] (tape L++a) b [] := by
  induction L generalizing b f with
  | nil => simp [source,cost,tape]
  | cons v L ih =>
    have h : cost (v::L)=fee v+cost L := rfl
    rw [source,h,←add_assoc,List.append_assoc,ih _ (fun w hw => ok w (List.mem_cons_of_mem _ hw)),
      push e c x _ b v (ok v List.mem_cons_self)]
    simp [tape,List.append_assoc]

end BitRace.OrbitEnd.Credit
