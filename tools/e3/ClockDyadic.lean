import tools.e3.ClockField
namespace BitRace.Replay.Composite.ClockField
open BitRace.EF.Criterion Sweep LucasSweep Third
open BitRace.Frame (buf buf_val val val_cons parts)

variable {A : Type}

def mask (keep : Bool) (P : A → Cmd A) (q : A) : Cmd A :=
  match P q with
  | .halt b => .halt (keep && b)
  | other => other

def changeEnd (keep : Bool) : Tree → Tree
  | .halt b => .halt (keep && b)
  | .tick t => .tick (changeEnd keep t)
  | .fork l r => .fork (changeEnd keep l) (changeEnd keep r)

theorem edited {P : A → Cmd A} {q : A} {u a b : Bits} {t : Tree}
    (keep : Bool) (r : Runs P q u a b t) :
    Runs (mask keep P) q u a b (changeEnd keep t) := by
  induction r with
  | halt h => exact .halt (by rw [mask,h])
  | read h _ ih => exact .read (by rw [mask,h]) ih
  | toss h _ _ l r => exact .toss (by rw [mask,h]) l r
  | putA h _ ih => exact .putA (by rw [mask,h]) ih
  | putB h _ ih => exact .putB (by rw [mask,h]) ih
  | getA h _ ih => exact .getA (by rw [mask,h]) ih
  | getB h _ ih => exact .getB (by rw [mask,h]) ih

theorem edited_time (k : ℕ) (keep ok : Bool) :
    changeEnd keep (timed k (.halt ok)) = timed k (.halt (keep && ok)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [timed_succ,timed_succ,changeEnd,ih]

theorem finish_time (k : ℕ) (ok : Bool) (z : Bits) :
    (timed k (.halt ok)).time z = k+1 ∧
    ((timed k (.halt ok)).accept z=true ↔ z.length=0 ∧ ok=true) := by
  induction k with
  | zero => cases z <;> simp [timed,Tree.time,Tree.accept]
  | succ k ih => rw [timed_succ,Tree.time,Tree.accept,ih.1];exact ⟨rfl,ih.2⟩

set_option exponentiation.threshold 16384
def radix (n : ℕ) := (2^16384 : ℕ)^ForceLoop.cols n.size
def test (n : ℕ) (l : Bits) := decide ((Marked.MontGuard.decode n (radix n) (val l))^(2^362)+1 ≡ 0 [MOD n])
def result (s n : ℕ) (l : Bits) :=
  if n ≡ 1 [MOD 2^363] then decide (s=362) && test n l else true

abbrev Slot (s : ℕ) := Table 16384 (2^363) s (ForceLoop.Addr 16384)
def gate (d : Codec 16384) (s : ℕ) : Slot s → Cmd (Slot s) :=
  full d (mask (decide (s=362)) (ForceLoop.code d)) (ForceLoop.entry 16384)

theorem complete (d : Codec 16384) (n s : ℕ) (pos : 0 < s) :
    Exact (gate d s) first n.bits [] [] (ForceLoop.total n.size s) (result s n) := by
  let W := (bits 16384+1)*steps 16384 n.size
  let t := ForceLoop.fee 16384 (ForceLoop.cols n.size) s
  have link : ∀ v, gate d s (Sum.inl v)=front d Sum.inl
      (fire (s:=s) (ForceLoop.entry 16384) s) v := fun _ => rfl
  have L := Nat.size_eq_bits_len n
  have h := ClockField.field link (t:=2*(W+1)+1+(s+t+1)) (b:=[]) (u:=n.bits) (s:=(0,1))
    (by decide) [] [] (by decide) rfl (result s n) (by omega)
  have eq : evalAt ((0,1) : Test (2^363)) n = 1 ↔ n ≡ 1 [MOD 2^363] := by
    rw [evalAt]
    simpa only [zero_add,one_mul,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff n 1 (2^363))
  simp only [List.nil_append,List.append_nil,Frame.decode_bits,L] at h
  have e : ForceLoop.total n.size s = 2*n.size+1+(W+1)+(2*(W+1)+1+(s+t+1)) := by
    unfold ForceLoop.total ForceLoop.load ForceLoop.width W t
    rw [step_eq,bits]
    ring
  rw [e]
  apply h
  · intro l hl hit
    have hit' := eq.mp hit
    have odd : Odd n := Nat.odd_iff.mpr (hit'.of_dvd (by decide +kernel : 2 ∣ 2^363))
    obtain ⟨hn,hr,hu⟩ := LucasWatch.fit (by decide : 0 < 16384) odd.pos
    have hx := (show val l < 2^n.size by simpa [hl] using Frame.val_lt l).trans_le (field_bound odd.pos)
    have hv := Marked.MontGuard.represented (x:=val l) odd.pos
      (((Nat.coprime_two_left.mpr odd).pow_left 16384).pow_left (ForceLoop.cols n.size))
    rw [mul_comm] at hv
    have a := ForceLoop.run (u:=[]) (a:=[]) d (by decide) hn odd hr hu hx hv (s-1)
    rw [Nat.sub_add_cancel pos,← tapeFor_succ,Nat.sub_add_cancel pos] at a
    have m := edited (decide (s=362)) a
    rw [edited_time,show (decide (s=362) && decide ((Marked.MontGuard.decode n ((2^16384)^ForceLoop.cols n.size) (val l))^(2^s)+1 ≡ 0 [MOD n])) =
        result s n l by
          rw [result,ite_eq_left hit']
          by_cases h : s=362
          · subst s;rfl
          · simp [h]] at m
    have j := Third.launch (R:=2^363) d (mask (decide (s=362)) (ForceLoop.code d))
      (ForceLoop.entry 16384) (b:=[]) s le_rfl
      (by rw [List.append_nil];exact m : Runs _ _ [] _
        (((List.range s).map (fun i => decide (i+1<s)))++[]) (timed t (.halt (result s n l))))
    rw [← timed_add] at j
    have r := ClockField.reverse link
      (stack (ready d (steps 16384 n.size) (val l) n) []).reverse (a:=[]) (u:=[])
      (f:=fun _ => result s n l) (t:=s+t+1)
    rw [List.reverse_reverse,List.append_nil,List.length_reverse,stack_len] at r
    apply r
    rw [step_eq]
    exact ⟨_,j,fun z => (finish_time _ _ z).1.le,fun z => (finish_time _ _ z).2⟩
  · intro miss l _
    rw [result,ite_eq_right (fun h => miss (eq.mpr h))]

end BitRace.Replay.Composite.ClockField
