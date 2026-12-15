import LucasNine

/-! 从一份标准帧连续交付两份结果。先由原输入及位号写 B，再切换到 A 的压缩写出状态。
只保留一份种子，A 原有结束位留在原处，B 的新结束位单独付费。 -/
namespace BitRace.EF.Criterion.LucasFork
open BitRace.Replay Sweep LucasSweep
open LucasTrie (Seed Cursor frame)
open LucasCache (span)
variable {K N : ℕ} {S : Type} {a b u : Bits} {tree : Tree}

abbrev Aux (K N : ℕ) (S : Type) := Cursor K N ⊕ S
abbrev Place (K N : ℕ) (S : Type) := LucasTrie.Addr K N (Aux K N S)

def go (s : Seed K N) (i : Fin (span K N+1)) : Place K N S := .inr (.inr (.inl (s,i)))
def start (s : Seed K N) : Place K N S := go s ⟨span K N,by omega⟩
def jump (out : S) : Place K N S := .inr (.inr (.inr out))

noncomputable section
variable (d : Codec K) (f g : Seed K N → Seed K N) (out : S)
    (next : S → Cmd (Place K N S))

def fill (s : Seed K N) (i : ℕ) : Place K N S :=
  if h : 0 < i ∧ i ≤ span K N then go s ⟨i-1,by omega⟩
  else LucasTrie.emit d (fun _ => Sum.inr out) (fun _ => false) (frame d (f s)).reverse

def control : Aux K N S → Cmd (Place K N S)
  | .inl (s,i) =>
    let bit := if i.val = span K N then false else ((frame d (g s))[i.val]?).getD false
    .putB bit (fill d f out s i.val)
  | .inr t => next t

def code := LucasTrie.code d start false (fun _ => Sum.inr out) (control d f g out next)
def entry (d : Codec K) : Place K N S := LucasTrie.load d start []

private theorem right (s : Seed K N) (i : ℕ) (hi : i ≤ span K N)
    (rest : Runs (code d f g out next) (fill d f out s 0) u a
        ((frame d (g s)).take i ++ b) tree) :
    Runs (code d f g out next) (fill d f out s i) u a b (timed i tree) := by
  induction i generalizing b with
  | zero => simpa [timed] using rest
  | succ i ih =>
    have h : i < (frame d (g s)).length := by rw [LucasTrie.frameLength];omega
    have eq : code d f g out next (fill d f out s (i+1)) =
        .putB (frame d (g s))[i] (fill d f out s i) := by
      rw [fill,dite_eq_left (by omega)]
      simp only [Nat.add_sub_cancel,go,code,LucasTrie.code,control,
        ite_eq_right (by omega : i ≠ span K N),List.getElem?_eq_getElem h,Option.getD_some]
    rw [timed_succ]
    apply Runs.putB eq
    apply ih (by omega)
    rw [List.take_succ_eq_append_getElem h] at rest
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using rest

def price (K N : ℕ) := 3*span K N+1

theorem run (s : Seed K N)
    (r : Runs (code d f g out next) (jump out) u
      (frame d (f s) ++ false::a) (frame d (g s) ++ false::b) tree) :
    Runs (code d f g out next) (entry d) u (frame d s ++ false::a) b (timed (price K N) tree) := by
  rw [show price K N = span K N + ((span K N + span K N)+1) by unfold price;omega,timed_add]
  apply LucasTrie.read
  rw [timed_succ,timed_add]
  apply Runs.putB (show code d f g out next (start s) =
    .putB false (fill d f out s (span K N)) by simp [code,start,go,LucasTrie.code,control])
  apply right _ _ _ _ _ s _ le_rfl
  rw [List.take_of_length_le (by rw [LucasTrie.frameLength]),fill,dite_eq_right (by omega)]
  exact LucasTrie.write d start false (fun _ => Sum.inr out) (control d f g out next)
    (f s) (fun _ => false) r

theorem embedded {s : S} {p : S → Cmd S} (r : Runs p s u a b tree) :
    Runs (code d f g out (fun q => LucasFocus.inject jump (p q))) (jump s) u a b tree := by
  induction r with
  | halt eq => exact .halt (by simp [code,jump,LucasTrie.code,control,eq,LucasFocus.inject])
  | read eq _ ih => exact .read (j := jump ∘ _) (by simp [code,jump,LucasTrie.code,control,eq,LucasFocus.inject]) ih
  | toss eq _ _ ih ij => exact .toss (j := jump ∘ _) (by simp [code,jump,LucasTrie.code,control,eq,LucasFocus.inject]) ih ij
  | getA eq _ ih => exact .getA (j := jump ∘ _) (by simp [code,jump,LucasTrie.code,control,eq,LucasFocus.inject]) ih
  | getB eq _ ih => exact .getB (j := jump ∘ _) (by simp [code,jump,LucasTrie.code,control,eq,LucasFocus.inject]) ih
  | putA eq _ ih => exact .putA (by simp [code,jump,LucasTrie.code,control,eq,LucasFocus.inject]) ih
  | putB eq _ ih => exact .putB (by simp [code,jump,LucasTrie.code,control,eq,LucasFocus.inject]) ih
end

theorem addresses (hk : 5 ≤ K) (hn : N ≤ 12) (S : Type) [Fintype S] :
    Fintype.card (Place K N S) ≤
      Fintype.card ((LucasBridge.Mode × PC (LucasFive.Old K) (bits K)) ⊕ S) := by
  conv_rhs => rw [Fintype.card_sum]
  apply le_trans _ (Nat.add_le_add_right (LucasNine.bank hk) _)
  simp only [Place,Aux,LucasTrie.Addr,Cursor,Seed,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,show Fintype.card LucasWatch.Verdict = 4 by simp [LucasWatch.Verdict]]
  have g : span K N+1 ≤ 1024*2^K := by
    have b : K < 2^K := Nat.lt_two_pow_self
    unfold span bits
    have := Nat.mul_le_mul_left (3*K+1+1) hn
    omega
  have r := Nat.mul_le_mul g (show (2^K)^N*(2^K)^N ≤ (2^K)^24 by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by positivity) (by omega))
  rw [mul_assoc,← pow_succ',show 24+1=25 by rfl] at r
  linarith only [r,Nat.zero_le ((2^K)^25)]

end BitRace.EF.Criterion.LucasFork
