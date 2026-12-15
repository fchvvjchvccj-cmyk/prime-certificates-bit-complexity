import LucasThin

/-! 去程不保存判号器。回程第一列后只保存单轮或回扫状态，
    让判号器借用不再活动的去程空间。 -/

namespace BitRace.EF.Criterion.LucasPhase

open BitRace.Replay Sweep MulDigit LucasSweep LucasPair LucasBridge
open LucasCache (Slot)
open LucasThin (Device Thin Stored)
open LucasWatch (Small watch)

variable {K : ℕ}

structure Plan (K : ℕ) extends Device K where
  Back : Type
  saveBack : Mem → Back
  readBack : Back → Mem
  valid : ∀ d m q c, readBack (saveBack (tick d m true q c).1) = (tick d m true q c).1

abbrev Rear (K : ℕ) :=
  ((Thin K × Core K × Option (Col K)) ⊕ (Slot K 2 × Core K)) × Look K

def store (q : Stored K) : Rear K :=
  match q.1 with
  | .inl (t,.rev p c) => (.inl (t,p,some c),q.2)
  | .inl (t,p) => (.inl (t,core p,none),q.2)
  | .inr v => (.inr v,q.2)

def read (q : Rear K) : Stored K :=
  match q.1 with
  | .inl (t,p,some c) => (.inl (t,.rev p c),q.2)
  | .inl (t,p,none) => (.inl (t,.plain p),q.2)
  | .inr v => (.inr v,q.2)

abbrev two (K : ℕ) : Plan K where
  toDevice := LucasThin.two K
  Back := Rear K
  saveBack := store
  readBack := read
  valid := by
    rintro d m ⟨⟨t,s⟩ | v,l⟩ c
    · cases s <;> rfl
    · rfl

variable (B : Plan K)

abbrev Plan.extend : Plan K where
  toDevice := B.toDevice.extend
  Back := Col K × B.Back
  saveBack q := (q.1,B.saveBack q.2)
  readBack q := (q.1,B.readBack q.2)
  valid := by
    intro d m q c
    exact Prod.ext rfl (B.valid d m q.2 c)

abbrev Pool := B.Mem ⊕ (B.Back × Small K)

def expand : Pool B → B.Mem × Small K
  | .inl q => (q,.empty)
  | .inr (q,v) => (B.readBack q,v)

def engine (d : Codec K) (m : Mode) (dir : Bool) : Rule (Pool B) (bits K) :=
  fun s c =>
    let q := expand B s
    let y := B.tick d m dir q.1 c
    (if dir then .inr (B.saveBack y.1,watch d (revCol y.2) q.2) else .inl y.1,y.2)

private theorem forward (d : Codec K) (m : Mode) (q : B.Mem) (l : List (Col K)) :
    walk (engine B d m false) (.inl q) l =
      let v := walk (B.tick d m false) q l
      (.inl v.1,v.2) := by
  induction l generalizing q with
  | nil => rfl
  | cons c l ih =>
    have h : engine B d m false (.inl q) c =
        (.inl (B.tick d m false q c).1,(B.tick d m false q c).2) := rfl
    simp only [walk,h,ih]

private theorem backward (d : Codec K) (m : Mode) (s : Pool B) (l : List (Col K)) :
    let v := walk (engine B d m true) s l
    (expand B v.1,v.2) =
      walk (LucasWatch.attach (B.tick d m) (watch d) true) (expand B s) l := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih =>
    have h := ih (engine B d m true s c).1
    dsimp only [walk] at h ⊢
    simp only [engine,expand,ite_true,B.valid] at h
    simp only [engine,ite_true,LucasWatch.attach]
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (congrArg (List.cons _) h2)

theorem simulate (d : Codec K) (m : Mode) (q : B.Mem) (l : List (Col K)) :
    let y := both (engine B d m) (.inl q) l
    (expand B y.1,y.2) =
      both (LucasWatch.attach (B.tick d m) (watch d)) (q,Small.empty) l := by
  have front (v : B.Mem) (cs : List (Col K)) :
      walk (LucasWatch.attach (B.tick d m) (watch d) false) (v,Small.empty) cs =
        let w := walk (B.tick d m false) v cs
        ((w.1,Small.empty),w.2) := by
    induction cs generalizing v with
    | nil => rfl
    | cons c cs ih =>
      have h : LucasWatch.attach (B.tick d m) (watch d) false (v,Small.empty) c =
          (((B.tick d m false v c).1,Small.empty),(B.tick d m false v c).2) := rfl
      simp only [walk,h,ih]
  simp only [both,forward,front]
  have h := backward B d m (.inl (walk (B.tick d m false) q l).1)
    (Sweep.flip (walk (B.tick d m false) q l).2)
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 (congrArg Sweep.flip h2)

end BitRace.EF.Criterion.LucasPhase
