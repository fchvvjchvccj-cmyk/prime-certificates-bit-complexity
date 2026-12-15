import LucasNineteen
import RaceCreditSum

/-! 共用一次模数读取生成两个不同的局部证据。始终保留原帧，允许未命中回退。 -/
namespace BitRace.EF.Criterion.LucasJoint
open BitRace.Replay Sweep BitRace.PowerClass BitRace.OrbitEnd.Credit
open LucasNorm LucasEnds BitRace.Frame.Watch
open LucasSweep (Full)
variable {K n x : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

def packets : List Packet := [⟨7,false⟩,⟨19,true⟩]

theorem score : total packets = 10 := by decide +kernel

def extra (n : ℕ) := decide ((n%7=3 ∨ n%7=5) ∧ (n%19)^9%19=1)

def bothOK (q : Memory K) := admit q && extra (value q)

theorem seven (h : n%7=3 ∨ n%7=5) : Packet.Valid n 9 ⟨7,false⟩ := by
  have cp : n.Coprime 7 := by
    rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec]
    rcases h with h|h <;> rw [h] <;> decide
  have p : period n 7 = 6 := by
    have pr : IsPrimitiveRoot (n:ZMod 7) 6 := by
      rw [← ZMod.natCast_mod n 7,IsPrimitiveRoot.iff (by decide)]
      rcases h with h|h <;> rw [h] <;> constructor
      all_goals first | decide | (intro i lo hi; interval_cases i <;> decide)
    exact pr.eq_orderOf.symm
  have local7 : Restricts n 7 :=
    Local.sound (u := none) ⟨by decide,cp,by rw [p,Nat.totient_prime (by decide)]⟩
  have pow : n^(2*9) ≡ 1 [MOD 7] := by
    rw [Nat.ModEq,Nat.pow_mod]
    rcases h with h|h <;> rw [h]
  exact ⟨by decide,⟨local7,pow⟩,by simp⟩

theorem joint (a : Restricts n 19) (ok : extra n = true) : Good n 9 packets := by
  have h := of_decide_eq_true ok
  have power : n^9 ≡ 1 [MOD 19] := by rw [Nat.ModEq,Nat.pow_mod]; exact h.2
  have long : n^(2*9) ≡ 1 [MOD 19] := by
    rw [mul_comm, pow_mul]
    simpa using power.pow 2
  refine ⟨by simp [Ordered,packets],?_⟩
  intro z hz
  simp only [packets,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  · exact seven h.1
  · exact ⟨by decide,⟨a,long⟩,fun _ => power⟩

variable (d : Full K) (w : Mont.Ext K)

theorem sound (hn : n < (2^K)^9) (hit : bothOK (memory d w n x) = true) :
    Good n 9 packets := by
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp hit
  have eq := recovered d w hn ((valid d w hn).mp a).1
  rw [eq] at b
  exact joint (LucasNineteen.sound d w hn a 0).2 b

theorem run (hn : n < (2^K)^9) (go : Bool → S) {L : S → Cmd S}
    (r : (bothOK (memory d w n x) = true → Good n 9 packets) →
      Runs L (go (bothOK (memory d w n x))) u (stack (BitRace.Frame.ready d w 9 n x) a) b tree) :
    Runs (table (act (plain (scan d w))) (go ∘ bothOK) L) (.inl (.enter false (start K))) u
      (stack (BitRace.Frame.ready d w 9 n x) a) b (timed (Sweep.cost (Mont.wide K) 9) tree) := by
  rw [← LucasBatch.frameSize d w 9 n x]
  apply observe
  exact r (sound d w hn)

/-- 不限定平方根是二的幂。给出一整类可命中的输入。 -/
theorem family {a b : ℕ} (lo : 19*b^2 < 2^K) (hi : a^2 < 2^K)
    (eq : n = 19*b^2+(2^K)^8*a^2) (hn : n < (2^K)^9)
    (big : 1 < n) (unit : Nat.Coprime (2*b) n) (cop : n.Coprime 19)
    (six : (n%19)^6%19 ≠ 1) (more : extra n = true) (x : ℕ) :
    bothOK (memory d w n x) = true := by
  obtain ⟨clear,hx,hy⟩ := generate d w lo hi eq x
  rw [bothOK,Bool.and_eq_true,valid d w hn,recovered d w hn clear,hx,hy]
  refine ⟨⟨clear,⟨?_,big,unit,cop,(ninth cop).mpr six⟩⟩,more⟩
  rw [eq];ring

open Mont BitRace.Marked.MontGuard
open MulDigit (lane Digit)

private theorem unchanged (N n t y x : ℕ) (q : Memory K) :
    (sheet d w N 0 y n t 0 x).foldl (scan d w) q =
      (BitRace.Frame.ready d w N n x).foldl (scan d w) q := by
  induction N generalizing n t y x q with
  | zero => rfl
  | succ N ih =>
    unfold BitRace.Frame.ready at *
    rw [sheet_cons,sheet_cons,List.foldl_cons,List.foldl_cons]
    simp only [Nat.zero_div,scan,digitN,Equiv.symm_apply_apply,lane] at *
    apply ih

/-- 复位五轨时同时拿到两个局部结论，不增加另一趟栈扫描。 -/
theorem fused {t y : ℕ} (hn : n < (2^K)^9) (ht : t < (2^K)^9) (hx : x < (2^K)^9)
    (go : Bool → Bool → S) {L : S → Cmd S}
    (r : (bothOK (memory d w n x) = true → Good n 9 packets) →
      Runs L (go (decide (t=x)) (bothOK (memory d w n x))) u
        (stack (BitRace.Frame.ready d w 9 n x) a) b tree) :
    Runs (table (act (watch (restore d w) (scan d w))) (fun p => go p.1 (bothOK p.2)) L)
      (.inl (.enter false (true,start K))) u (stack (sheet d w 9 0 y n t 0 x) a) b
      (timed (Sweep.cost (wide K) 9) tree) := by
  rw [← congrArg (Sweep.cost (wide K)) (sheet_length d w 9 0 y n t 0 x)]
  apply BitRace.Frame.Watch.execute
  obtain ⟨out,same⟩ := restored d w true n y ht hx
  have flag : (walk (restore d w) true (sheet d w 9 0 y n t 0 x)).1 = decide (t=x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [same,decide_eq_true_eq,eq_self,true_and]
  rw [watched]
  simp only [flag,out,unchanged]
  exact r (sound d w hn)

theorem memory_size (K : ℕ) :
    Fintype.card (Memory K) = (2^K+1)*(2^K*2) := by
  simp [Memory,Digit]

end BitRace.EF.Criterion.LucasJoint
