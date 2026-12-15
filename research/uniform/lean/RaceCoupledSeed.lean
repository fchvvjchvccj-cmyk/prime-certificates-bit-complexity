import RaceCoupledLoad

/-! 与第一趟共用的种子不会为每位增加一次整帧往返。 -/
namespace BitRace.Replay.Composite.Clock.Seeded
open Columns ForceLoop
variable {Q : Type} (P : Core Q wide) (enc : Codec) (sel : Select)

def count (sel : Select) : ℕ → ℕ → ℕ
  | _,0 => 0
  | i,t+1 => (if sel i then 1 else 0) + count sel (if i+1<16384 then i+1 else 0) t

theorem count_le (i t : ℕ) : count sel i t ≤ t := by
  induction t generalizing i with
  | zero => simp [count]
  | succ t ih =>
    rw [count];specialize ih (if i+1<16384 then i+1 else 0);split <;> omega

def bill (sel : Select) (i t : ℕ) := t+1+(wide+1)*((i+t)/16384+1)+count sel i t

theorem words (b : ℕ) (v z u : Bits) (xs : List (Row wide)) (hv : v.length<16384)
    (len : (v.length+u.length)/16384+1+xs.length=cols b) (c : Bits) :
    (feed P enc sel v z xs u).time c ≤ bill sel v.length u.length+13+16*step b := by
  induction u generalizing v z xs c with
  | nil =>
    have l : (enc v z::xs).length=cols b := by simp at len;rw [List.length_cons];omega
    have t : ∀ j, 0 ≤ j → j < 0+2^12 → ∀ w, (body P (enc v z::xs) j).time w ≤ 16*step b+1 := by
      intro j _ hj w
      apply (clipped _ _ _ _).trans
      rw [l,step,←mul_assoc 16]
      exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (range_pick j hj).2))
    have h := drawn _ _ _ t c
    rw [feed,Tree.time,time,bill,List.length_nil,count,add_zero,add_zero,Nat.div_eq_of_lt hv,zero_add,mul_one];omega
  | cons d u ih =>
    let f := fun x => if v.length+1<16384 then feed P enc sel (d::v) (x::z) xs u
      else pad (wide+1) (feed P enc sel [] [] (enc (d::v) (x::z)::xs) u)
    have h (x : Bool) (w : Bits) : (f x).time w+1+(if sel v.length then 1 else 0) ≤
        bill sel v.length (d::u).length+13+16*step b := by
      rw [bill,List.length_cons,count]
      rw [List.length_cons] at len
      unfold f
      split
      · rename_i g
        have a := ih (d::v) (x::z) xs g (by rw [List.length_cons];omega) w
        rw [bill,List.length_cons] at a
        rw [show v.length+(u.length+1)=v.length+1+u.length by omega];omega
      · rename_i g
        have a := ih [] [] (enc (d::v) (x::z)::xs) (by simp)
          (by rw [List.length_cons,List.length_nil];omega) w
        rw [bill,List.length_nil] at a
        rw [time,show (v.length+(u.length+1))/16384+1=(0+u.length)/16384+1+1 by omega,
          mul_add,mul_one];omega
    rw [feed,Tree.time]
    change (if sel v.length then Tree.fork (f false) (f true) else f false).time c+1 ≤ _
    cases e : sel v.length
    · simpa [e] using h false c
    · simp only [e,ite_true] at h
      cases c with
      | nil => simp only [ite_true,Tree.time];omega
      | cons x w => cases x
                    · exact h false w
                    · exact h true w

theorem all {n : ℕ} (big : 2097152 ≤ n.size) (c : Bits) :
    ((plan P enc sel).tree n).time c+1 < CM.V n.size := by
  have h := words P enc sel n.size [true] [false] n.bits [] (by decide)
    (by rw [Nat.size_eq_bits_len,List.length_singleton,List.length_nil,cols];omega) c
  rw [bill,Nat.size_eq_bits_len,List.length_singleton] at h
  have e : (1+n.size)/16384+1=cols n.size := by unfold cols;omega
  rw [e] at h
  have a := count_le sel 1 n.size
  have t := (bounds big).1
  have y := CM.two_sq_lt_three_V (by omega : 2048 ≤ n.size)
  have d : 128*16384*cols n.size ≤ 129*n.size+128 := by unfold cols;omega
  have p : 2097152*n.size≤n.size^2 := by nlinarith
  rw [show (wide+1)=147459 by decide] at h
  change (feed P enc sel [true] [false] [] n.bits).time c + 1 < _
  omega

theorem timed [Fintype Q] :
    ∃ k, ∃ e : Addr (PC Q) ≃ Fin (k+1), e (active (plan P enc sel).start)=0 ∧
      (∀ n c u, BitRace.run k ((plan P enc sel).machine e).ver false n c u =
        if ((plan P enc sel).tree n).time c+1 ≤ u then some (((plan P enc sel).tree n).accept c,[]) else none) ∧
      (∀ n z, z ∈ ((plan P enc sel).tree n).leaves → ∀ u,
        BitRace.run k ((plan P enc sel).machine e).gen true n z u =
        if ((plan P enc sel).tree n).cost z ≤ u then some (((plan P enc sel).tree n).accept z,z) else none) ∧
      ∀ n : ℕ, 2097152 ≤ n.size → ∀ c, ((plan P enc sel).machine e).v n c < CM.V n.size := by
  obtain ⟨k,e,h⟩ := addresses (plan P enc sel).start
  exact ⟨k,e,h,(plan P enc sel).ver_fuel e h,fun n _ hz => (plan P enc sel).gen_fuel e h n hz,
    fun _ big => all P enc sel big⟩
end BitRace.Replay.Composite.Clock.Seeded
