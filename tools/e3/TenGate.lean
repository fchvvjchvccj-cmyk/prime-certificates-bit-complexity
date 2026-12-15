import tools.e3.TenTable

/-! 从标准三轨帧读取低位在顶的整段。拒绝时直接停机，放行时将原帧交还后继。 -/
namespace BitRace.Replay.Composite.JetGate.TenFrame.Gate
open BitRace.EF.Criterion BitRace.EF.Criterion.Sweep ShapeTest.Power
open LucasSweep (Codec Full ready)
open LucasTrie (Seed seed frame)
open LucasCache (span)
variable {K N n x : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

abbrev Addr (K N : ℕ) (S : Type) := LucasTrie.Addr K N (Option S)
def jump (s : S) : Addr K N S := .inr (.inr (some s))

noncomputable section
variable (d : Codec K) (exit : S) (next : S → Cmd (Addr K N S))

def choose (s : Seed K N) : Addr K N S :=
  if keep K N s.2.val s.1.val then
    LucasTrie.emit d (fun _ => some exit) (fun _ => false) (LucasTrie.frame d s).reverse
  else .inr (.inr none)

def control : Option S → Cmd (Addr K N S)
  | none => .halt false
  | some s => next s

def code : Addr K N S → Cmd (Addr K N S) :=
  LucasTrie.code d (choose d exit) false (fun _ => some exit) (control next)

def entry : Addr K N S := LucasTrie.load d (choose d exit) []

theorem stop (hx : x < (2^K)^N) (hn : n < (2^K)^N) (hit : keep K N n x=false) :
    Runs (code d exit next) (entry d exit) u (stack (ready d N x n) a) b
      (timed (span K N) (.halt false)) := by
  rw [stack,← LucasTrie.frameSeed d hx hn]
  apply LucasTrie.read
  have sx : (LucasTrie.seed K N x n).1.val=x := Nat.mod_eq_of_lt hx
  have sn : (LucasTrie.seed K N x n).2.val=n := Nat.mod_eq_of_lt hn
  rw [choose,sx,sn,hit,ite_eq_right (by decide)]
  exact .halt rfl

theorem pass (hx : x < (2^K)^N) (hn : n < (2^K)^N) (ok : keep K N n x=true)
    (r : Runs (code d exit next) (jump exit) u (stack (ready d N x n) a) b tree) :
    Runs (code d exit next) (entry d exit) u (stack (ready d N x n) a) b
      (timed (span K N + span K N) tree) := by
  rw [stack,← LucasTrie.frameSeed d hx hn] at r ⊢
  rw [timed_add]
  apply LucasTrie.read
  have sx : (LucasTrie.seed K N x n).1.val=x := Nat.mod_eq_of_lt hx
  have sn : (LucasTrie.seed K N x n).2.val=n := Nat.mod_eq_of_lt hn
  rw [choose,sx,sn,ite_eq_left ok]
  exact LucasTrie.write d (choose d exit) false (fun _ => some exit) (control next)
    (LucasTrie.seed K N x n) (fun _ => false) r

theorem addresses (hk : 5 ≤ K) (hn : N ≤ 12) (S : Type) [Fintype S] :
    Fintype.card (Addr K N S) ≤
      Fintype.card ((LucasBridge.Mode × PC (LucasFive.Old K) (LucasSweep.bits K)) ⊕ S) := by
  have h := LucasNine.addresses hk hn (LucasNine.lengthFits hk) S
  refine le_trans ?_ h
  simp only [Addr,LucasResident.Addr,LucasTrie.Addr,LucasResident.Aux,Fintype.card_sum,
    Fintype.card_option,Fintype.card_fin]
  omega

end
end BitRace.Replay.Composite.JetGate.TenFrame.Gate
