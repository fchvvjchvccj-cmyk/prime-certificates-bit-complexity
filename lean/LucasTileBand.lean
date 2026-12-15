import LucasTileClock

/-! 外部输入为一元长度前缀和任意尾部。只用常数个装带地址，不把段长硬编码。
初始 A 栈已经装好标准帧，B 可以有任意栈底。 -/
namespace BitRace.EF.Criterion.LucasTileBand
open BitRace.Replay Sweep LucasSweep
open LucasTileDispatch (narrow)
variable {K N n x v t : ℕ} {S : Type} {a b u : Bits} {tree : Tree}

abbrev Place (K : ℕ) (S : Type) := LucasTileDispatch.Place K (Fin 3 ⊕ S)

def atSlot (i : Fin 3) : Place K S := narrow (.inr (.inl i))
def jump (s : S) : Place K S := narrow (.inr (.inr s))

def choose (o : Option Bool) : Place K S :=
  if o.getD false then atSlot 2 else LucasTileDispatch.entry K _

variable (d : Codec K) (e : Codec (K*3)) (out : S) (next : S → Cmd (Place K S))

noncomputable def program : Place K S → Cmd (Place K S) :=
  LucasTileDispatch.program d e (.inr out) (fun
    | .inl i => if i=1 then .read choose else .putB (decide (i=2)) (atSlot 1)
    | .inr s => next s)

private theorem feed (m : ℕ)
    (r : Runs (program d e out next) (LucasTileDispatch.entry K _) u a
      (List.replicate m true ++ b) tree) :
    Runs (program d e out next) (atSlot 1) (tape m u) a b (timed (2*m+1) tree) := by
  induction m generalizing b with
  | zero =>
    rw [timed_succ]
    exact Runs.read (j := choose) rfl r
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+1+1+1 by omega,timed_succ,timed_succ,tape,List.replicate_succ,List.cons_append]
    apply Runs.read (j := choose) rfl
    apply Runs.putB (show program d e out next (atSlot 2) = .putB true (atSlot 1) by rfl)
    apply ih
    simpa [List.replicate_succ',List.append_assoc] using r

def total (K N L : ℕ) := 2*L + LucasTileDispatch.total K N L

theorem run (hN : 0 < N) (ho : Odd n) (hr : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z, z < 2*n → z ≡ (2^K)^N*v^(2^(t+1)) [MOD n] →
      Runs (program d e out next) (jump out) u (stack (ready d N z n) a) b tree) :
    Runs (program d e out next) (atSlot 0) (tape t u) (stack (ready d N x n) a) b
      (timed (total K N (t+1)) tree) := by
  rw [total,timed_add,show 2*(t+1)=2*t+1+1 by omega,timed_succ]
  apply Runs.putB (show program d e out next (atSlot 0) = .putB false (atSlot 1) by rfl)
  apply feed
  unfold program at *
  exact LucasTileDispatch.run d e (Sum.inr (α := Fin 3) out) _ hN ho hr hx hv r

theorem addresses (hk : 5 ≤ K) (S : Type) [Fintype S] :
    Fintype.card (BitRace.Replay.Addr (Place K S)) ≤
      Fintype.card (LucasTileRoom.Bank K) + 3*Fintype.card S := by
  have h := LucasTileRoom.room hk (Fin 3 ⊕ S)
  rw [Fintype.card_sum (α := Fin 3),Fintype.card_fin] at h
  have eq (T : Type) [Fintype T] : Fintype.card (BitRace.Replay.Addr T) = 3*Fintype.card T+2 := by
    unfold BitRace.Replay.Addr
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
    omega
  rw [eq]
  unfold Place
  omega

theorem limit (L : ℕ) : total 16384 9 L ≤ 16*131072^2/25 ↔ L ≤ 2070 := by
  rw [total,LucasTileClock.exactTime]
  norm_num [LucasTileClock.rounds,LucasTileClock.pass]
  omega

end BitRace.EF.Criterion.LucasTileBand
