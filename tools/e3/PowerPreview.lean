import tools.e3.PowerRuns

/-! 读入期间若已能确定长度，就直接查表。低字节不同也可直接放行。 -/
namespace BitRace.Replay.Composite.ShapeTest.Power

open Stride Early BitRace.EF.Criterion BitRace.EF.Criterion.Sweep BitRace.Frame.Watch

variable {d n b r g t j k : ℕ} {xs : Rows} {gs : List ℕ}
variable {S : Type} {L : S → Cmd S} {u a v : Bits} {tree : Tree}

def peek (d : ℕ) (q : Stride.Summary) : Option Bool :=
  if q.ok then
    if q.more then none
    else some (!(primeFlag d && finalTest d (q.ref.getD 0).val))
  else some false

theorem peek_spec (d g : ℕ) (gs : List ℕ) :
    ∀ y, peek d (collect fresh (g::gs)) = some y →
      (y = true ↔ wrong d (primeFlag d) (g::gs)) := by
  have hd := header g gs
  intro y h
  rw [peek,hd.1] at h
  rw [head_iff]
  by_cases eq : (collect fresh (g::gs)).ok = true
  · rw [ite_eq_left eq] at h
    split at h
    · contradiction
    next more =>
      have small : ∀ a ∈ g::gs, a < Rad := by simpa using mt hd.2.2.mpr more
      have lo := small g (by simp)
      have all (k : ℕ) (hk : k ∈ gs) : k=g := by
        have := hd.2.1.mp eq k hk
        rwa [Nat.mod_eq_of_lt (small k (by simp [hk])),Nat.mod_eq_of_lt lo] at this
      rw [← Option.some.inj h,Option.getD_some,show (tag g).1.val = g from Nat.mod_eq_of_lt lo,
        Bool.not_eq_true',Bool.eq_false_iff,Ne,Bool.and_eq_true,final_iff (lo.trans_le (wide d)),
        and_iff_right all]
  · rw [ite_eq_right eq] at h
    rw [← Option.some.inj h]
    exact iff_of_false Bool.false_ne_true (fun u => eq (hd.2.1.mpr fun a ha => by rw [u.1 a ha]))

def startAt (d : ℕ) (go : Bool → S) : Option Bool → BoardAt d S
  | none => .inl .init
  | some y => .inr (.inr (.inr (go y)))

theorem measured (d : ℕ) (gs : List ℕ) (big : 1 < raw gs) :
    ∃ y j, (y = true ↔ wrong d (primeFlag d) gs) ∧ j ≤ rounds (raw gs).size ∧
      ∀ {S : Type} (go : Bool → S) (L : S → Cmd S) (tree : Tree),
        Runs L (go y) [] (raw gs).bits.reverse [] tree →
        Runs (mount d go L) (startAt d go (peek d (collect fresh gs))) [] (raw gs).bits.reverse []
          (timed (if j=0 then 0 else Stride.bill (raw gs).size j) tree) := by
  cases fast : peek d (collect fresh gs) with
  | some y =>
    have e : y=true ↔ wrong d (primeFlag d) gs := by
      cases gs with
      | nil => exact (big.ne rfl).elim
      | cons g gs => exact peek_spec d g gs y fast
    refine ⟨y,0,e,Nat.zero_le _,?_⟩
    intro S go L tr run
    apply Frame.swapped
    apply entering
    apply continue_motor
    apply leaving
    exact Frame.swapped run
  | none =>
    obtain ⟨eq,_,ls,_⟩ := rows_eq gs
    have nz : seedRows gs ≠ [] := by
      cases gs with
      | nil => exact (big.ne rfl).elim
      | cons => simp [seedRows]
    have first : (raw gs).bits = true :: (raw gs).bits.tail := by rw [(binary gs).2];rfl
    have len : (raw gs).bits.tail.length+1 = (raw gs).size := by
      exact (congrArg List.length first.symm).trans (Nat.size_eq_bits_len _)
    let m := ((raw gs).size.size-1)/8
    have room (a : ℕ) (ha : a ∈ lens (seedRows gs)) : a < radix d^(m+1) := by
      rw [ls] at ha
      let row : Row := (List.replicate a true,true)
      have mem : row ∈ seedRows gs := List.mem_map.mpr ⟨a,ha,rfl⟩
      have sm : (data row).length ≤ (tape (seedRows gs)).length := by
        obtain ⟨l,r,e⟩ := List.append_of_mem mem
        rw [Stride.tape,e,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append]
        omega
      rw [eq] at sm
      simp [data,row,feed,Nat.size_eq_bits_len] at sm
      have hi : (raw gs).size < 2^((raw gs).size.size) := Nat.lt_size_self _
      apply (show a < (raw gs).size from by omega).trans
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (wide d) (m+1))
      rw [show Rad = 2^8 from rfl,← pow_mul]
      exact hi.trans_le (Nat.pow_le_pow_right (by decide) (by unfold m;omega))
    obtain ⟨y,j,p,pos,hi,iff⟩ := Power.find_path m _ (primeFlag d) nz room
    rw [ls] at iff
    refine ⟨y,j,iff,hi,?_⟩
    intro S go L tr run
    rw [ite_eq_right pos.ne']
    have ready := mounted go p (raw gs).bits.tail (u:=[]) (v:=[]) (tree:=tr) (L:=L) eq
    rw [len,← first] at ready
    exact ready run

end BitRace.Replay.Composite.ShapeTest.Power
