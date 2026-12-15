import LucasPhase

/-! 只要求扫描从空前瞻启动，并在低位回写后比较输出，允许丢弃失效字段。 -/
namespace BitRace.EF.Criterion.LucasPhase

open BitRace.Replay Sweep MulDigit LucasSweep LucasPair LucasBridge
open LucasThin (Control finish)
open LucasWatch (Small watch)

variable {K : ℕ}

structure Driver (K : ℕ) where
  len : ℕ
  Payload : Type
  beginAt : Codec K → Mode → List (Col K) → LucasThin.Control K → Payload
  run : Codec K → Mode → Bool → Rule Payload (bits K)
  unload : Codec K → Mode → Payload → (Addr K Unit × List (Col K)) × Small K
  correct : ∀ d m l q r, l.length = len → q.2 = (none,none) →
    let y := both (run d m) (beginAt d m l q) r
    let v := both (LucasBridge.engine d m) q r
    (unload d m y.1,y.2) = ((finish d () m v.1 l,v.2.foldr (watch d) .empty),v.2)

abbrev Plan.driver (B : Plan K) : Driver K where
  len := B.len
  Payload := Pool B
  beginAt d _ l q := .inl (B.store d l q)
  run := engine B
  unload d m p := (B.close d () m (expand B p).1,(expand B p).2)
  correct := by
    intro d m l q r hl _
    have sim := simulate B d m (B.store d l q) r
    dsimp only at sim
    rw [LucasWatch.attached,B.toDevice.upper] at sim
    have hp := congrArg Prod.fst sim
    have ho := congrArg Prod.snd sim
    dsimp only at hp ho ⊢
    rw [hp,ho]
    dsimp only
    rw [B.lower d () m _ _ hl]

instance : Coe (Plan K) (Driver K) := ⟨Plan.driver⟩

/-- 将程序数据与全域模拟义务分开。固定宽度时只要求实际会启动的往返。 -/
structure Kernel (K : ℕ) where
  len : ℕ
  Payload : Type
  beginAt : Codec K → Mode → List (Col K) → LucasThin.Control K → Payload
  run : Codec K → Mode → Bool → Rule Payload (bits K)
  unload : Codec K → Mode → Payload → (Addr K Unit × List (Col K)) × Small K

abbrev Driver.kernel (B : Driver K) : Kernel K :=
  ⟨B.len,B.Payload,B.beginAt,B.run,B.unload⟩

instance : Coe (Driver K) (Kernel K) := ⟨Driver.kernel⟩

def phase (K N x i : ℕ) : Mode → LucasPair.State K
  | .pair => sched K N x i
  | .last => .plain (LucasSweep.init K x i)
  | .cross => .start (LucasSweep.init K x i) (some (boot true 0))

def Kernel.Matches (B : Kernel K) (d : Codec K) (m : Mode)
    (q : LucasThin.Control K) (l r : List (Col K)) : Prop :=
  let g := LucasBridge.engine d m
  let x := walk (g false) q l
  let y := both (B.run d m) (B.beginAt d m x.2 x.1) r
  let v := both g x.1 r
  (B.unload d m y.1,y.2) = ((finish d () m v.1 x.2,v.2.foldr (watch d) .empty),v.2)

def Kernel.Covers (B : Kernel K) (e : Full K) (d : Codec K) (N : ℕ) : Prop :=
  ∀ (m : Mode) (x n i : ℕ), x < (2^K)^N → n < (2^K)^N → i < N →
    let l := LucasSweep.input e d N x n i
    B.Matches d m (phase K N x i m,none,none) (l.take B.len) (l.drop B.len)

theorem Driver.matchesAt (B : Driver K) (d : Codec K) (m : Mode)
    (q : LucasThin.Control K) (l r : List (Col K)) (hl : l.length = B.len)
    (hq : q.2 = (none,none)) : B.kernel.Matches d m q l r := by
  have same (cs : List (Col K)) (v : LucasThin.Control K) :
      (walk (LucasBridge.engine d m false) v cs).1.2 = v.2 := by
    induction cs generalizing v with
    | nil => rfl
    | cons c cs ih => rw [walk,ih];rfl
  exact B.correct d m _ _ r ((length_walk _ _ _).trans hl) ((same l q).trans hq)

theorem Driver.covers (B : Driver K) (e : Full K) (d : Codec K) {N : ℕ} (hh : B.len ≤ N) :
    B.kernel.Covers e d N := by
  intro m x n i _ _ _ l
  apply B.matchesAt _ _ _ _ _ _ rfl
  have h : l.length = N := by
    unfold l LucasSweep.input
    split
    · exact LucasCache.size _ _ _ _
    · rw [Mont.frame,List.length_map,length_rows]
  rw [List.length_take,h,Nat.min_eq_left hh]

end BitRace.EF.Criterion.LucasPhase
