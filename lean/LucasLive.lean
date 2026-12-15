import LucasDriver

/-! 去程和回程分别编码仍能影响后继的字段。后缀为空也要执行转向。 -/
namespace BitRace.EF.Criterion.LucasLive

open BitRace.Replay Sweep MulDigit LucasSweep LucasPair LucasBridge
open LucasThin (Thin finish)
open LucasWatch (Small watch)

variable {K : ℕ}

abbrev Front (K : ℕ) := Thin K × Core K ×
  ((Bool × Bool × Col K) ⊕ (Option (Thin K) × Option (Core K)))
abbrev Rear (K : ℕ) := Bool × Thin K × Col K × Fin (2*2^K) × Bool × Digit K × Look K

def trim (d : Codec K) (a : Col K) : Thin K :=
  let (x,n,_,h) := d.symm a
  (x,n,h)

def pad (d : Codec K) (t : Thin K) := d (t.1,t.2.1,0,t.2.2)

/-- 首级等待第二级启动时保留完整延迟列。两级都已启动才丢弃累积块。 -/
def packF (d : Codec K) (a b : Col K) : LucasPair.State K → Front K
  | .plain p => (trim d a,p,.inl (true,false,b))
  | .rev p c => (trim d b,p,.inl (false,false,c))
  | .lag p c none => (trim d b,p,.inl (false,true,c))
  | .lag p c (some q) => (trim d b,p,.inr (some (trim d c),some q))
  | .start p q => (trim d b,p,.inr (none,q))

def unpackF (d : Codec K) : Front K → Col K × Col K × LucasPair.State K
  | (t,p,.inl (true,_,b)) => (pad d t,b,.plain p)
  | (t,p,.inl (false,false,c)) => (pad d t,pad d t,.rev p c)
  | (t,p,.inl (false,true,c)) => (pad d t,pad d t,.lag p c none)
  | (t,p,.inr (some c,q)) => (pad d t,pad d t,.lag p (pad d c) q)
  | (t,p,.inr (none,q)) => (pad d t,pad d t,.start p q)

def front (d : Codec K) (m : Mode) : Rule (Front K) (bits K) := fun f c =>
  let (a,b,s) := unpackF d f
  let v := frontWith (decide (m = .cross)) d s c
  (packF d a b v.1,v.2)

@[simp] private theorem trim_pad (d : Codec K) (t : Thin K) : trim d (pad d t) = t := by
  simp [trim,pad]

@[simp] private theorem shift (r : Bool) (d : Codec K) (c : Col K) (z : Digit K) :
    relay r d (pad d (trim d c)) z = relay r d c z := by
  simp [relay,put,pad,trim]

private theorem front_eq (d : Codec K) (m : Mode) (a b : Col K) (s : LucasPair.State K)
    (c : Col K) :
    front d m (packF d a b s) c =
      let v := frontWith (decide (m = .cross)) d s c
      (packF d a b v.1,v.2) := by
  cases s with
  | lag p c q => cases q <;> simp [front,packF,unpackF,frontWith]
  | start p q => cases q <;> simp [front,packF,unpackF,frontWith]
  | _ => simp [front,packF,unpackF,frontWith]

/-- 双轮先冲刷末级，单轮直接保留第二列。回扫不再读取乘数和消元系数。 -/
def packR (d : Codec K) (m : Mode) (a b : Col K) (q : LucasThin.Control K) : Rear K :=
  let (p,c) := flushWith (decide (m = .cross)) d q.1
  match q.1 with
  | .plain u => (true,trim d a,b,u.carry,u.mark,u.prior,q.2)
  | _ => (false,trim d b,c,p.carry,p.mark,p.prior,q.2)

def turn (d : Codec K) (m : Mode) (f : Front K) : Rear K :=
  let (a,b,s) := unpackF d f
  packR d m a b (s,none,none)

private theorem turn_eq (d : Codec K) (m : Mode) (a b : Col K) (s : LucasPair.State K) :
    turn d m (packF d a b s) = packR d m a b (s,none,none) := by
  cases s with
  | lag p c q => cases q <;> simp [turn,packF,unpackF,packR,flushWith]
  | _ => simp [turn,packF,unpackF,packR,flushWith]

def unpackR (d : Codec K) (r : Rear K) : Col K × Col K × LucasThin.Control K :=
  let (one,t,c,z,h,y,l) := r
  let p : Core K := ⟨false,0,0,z,h,y⟩
  if one then (pad d t,c,.plain p,l) else (pad d t,pad d t,.rev p c,l)

def rear (d : Codec K) (m : Mode) : Rule (Rear K) (bits K) := fun r c =>
  let (a,b,q) := unpackR d r
  let v := LucasBridge.engine d m true q c
  (packR d m a b v.1,v.2)

def close (d : Codec K) (m : Mode) (r : Rear K) :=
  let (a,b,q) := unpackR d r
  finish d () m q [a,b]

private theorem rear_eq (d : Codec K) (m : Mode) (a b : Col K) (q : LucasThin.Control K)
    (c : Col K) :
    rear d m (packR d m a b q) c =
      let v := LucasBridge.engine d m true q c
      (packR d m a b v.1,v.2) := by
  obtain ⟨s,l⟩ := q
  cases s <;> simp only [rear,packR,unpackR,ite_true,Bool.false_eq_true,ite_false,
    LucasBridge.engine,LucasWatch.attach,ruleWith,rearWith,flushWith,trim_pad] <;> rfl

private theorem close_eq (d : Codec K) (m : Mode) (a b : Col K) (q : LucasThin.Control K) :
    close d m (packR d m a b q) = finish d () m q [a,b] := by
  obtain ⟨s,l⟩ := q
  obtain ⟨⟨x,n,z,h⟩,rfl⟩ := d.surjective a
  obtain ⟨⟨y,p,w,i⟩,rfl⟩ := d.surjective b
  cases s <;> simp only [close,packR,unpackR,ite_true,Bool.false_eq_true,ite_false,
    pad,trim,Equiv.symm_apply_apply,LucasThin.finish,Sweep.flip,List.map_cons,List.map_nil,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,walk,
    LucasBridge.engine,LucasWatch.attach,ruleWith,rearWith,flushWith,LucasSweep.step,
    Mont.rev_rev,LucasSweep.back,Mont.back,LucasBridge.wire,core,LucasBridge.after,resume]


abbrev Phase (K : ℕ) := Front K ⊕ (Rear K × Small K)
abbrev Extra (K : ℕ) := Col K × Col K × Col K
abbrev Payload (K : ℕ) := Extra K × Phase K

def readR (d : Codec K) (m : Mode) : Phase K → Rear K × Small K
  | .inl f => (turn d m f,.empty)
  | .inr r => r

def run (d : Codec K) (m : Mode) (dir : Bool) : Rule (Payload K) (bits K) := fun (e,s) c =>
  if dir then
    let (r,w) := readR d m s
    let v := rear d m r c
    ((e,.inr (v.1,watch d (revCol v.2) w)),v.2)
  else match s with
  | .inl f =>
    let v := front d m f c
    ((e,.inl v.1),v.2)
  | .inr _ => ((e,s),c)

private theorem forward (d : Codec K) (m : Mode) (a b : Col K) (e : Extra K)
    (s : LucasPair.State K) (l : List (Col K)) :
    (walk (run d m false) (e,.inl (packF d a b s)) l =
      let v := walk (LucasBridge.engine d m false) (s,none,none) l
      ((e,.inl (packF d a b v.1.1)),v.2)) ∧
    (walk (LucasBridge.engine d m false) (s,none,none) l).1.2 = (none,none) := by
  induction l generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons c l ih =>
    have h := ih (frontWith (decide (m = .cross)) d s c).1
    simp only [walk,run,Bool.false_eq_true,ite_false,front_eq,LucasBridge.engine,
      LucasWatch.attach,ruleWith] at h ⊢
    rw [h.1]
    exact ⟨rfl,h.2⟩

private theorem backward (d : Codec K) (m : Mode) (a b : Col K) (e : Extra K)
    (s : Phase K) (q : LucasThin.Control K) (w : Small K)
    (hs : readR d m s = (packR d m a b q,w)) (l : List (Col K)) :
    let y := walk (run d m true) (e,s) l
    let v := walk (LucasWatch.attach (LucasBridge.engine d m) (watch d) true) (q,w) l
    ((y.1.1,readR d m y.1.2),y.2) = ((e,packR d m a b v.1.1,v.1.2),v.2) := by
  induction l generalizing s q w with
  | nil => simp only [walk,hs]
  | cons c l ih =>
    let v := LucasBridge.engine d m true q c
    let u := watch d (revCol v.2) w
    have h := ih (.inr (packR d m a b v.1,u)) v.1 u rfl
    simp only [walk,run,ite_true,hs,rear_eq,LucasWatch.attach]
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (congrArg (List.cons v.2) h₂)

/-- 额外驻留列按高到低收尾，判号交给外层在完整低位上统一处理。 -/
def drainLow (d : Codec K) (m : Mode) (r : Rear K) :
    List (Col K) → LucasBridge.Addr K Unit × List (Col K)
  | [] => close d m r
  | c::cs =>
    let v := rear d m r (revCol c)
    let z := drainLow d m v.1 cs
    (z.1,z.2 ++ [revCol v.2])

private theorem drainLow_eq (d : Codec K) (m : Mode) (a b : Col K) (q : LucasThin.Control K)
    (l : List (Col K)) :
    drainLow d m (packR d m a b q) l = finish d () m q ([a,b] ++ l.reverse) := by
  induction l generalizing q with
  | nil => simpa [drainLow] using close_eq d m a b q
  | cons c l ih =>
    rw [drainLow,rear_eq]
    dsimp only
    rw [ih]
    simp [LucasThin.finish,Sweep.flip,walk]

def unloadMore (extra : List (Col K)) (d : Codec K) (m : Mode) (p : Payload K) :=
  let ((c,i,j),s) := p
  let (r,w) := readR d m s
  (drainLow d m r (extra.reverse ++ [j,i,c]),w)

theorem simulateMore (extra : List (Col K)) (d : Codec K) (m : Mode) (a b c i j : Col K)
    (s : LucasPair.State K) (l : List (Col K)) :
    let y := both (run d m) ((c,i,j),.inl (packF d a b s)) l
    let v := both (LucasBridge.engine d m) (s,none,none) l
    (unloadMore extra d m y.1,y.2) =
      ((finish d () m v.1 ([a,b,c,i,j] ++ extra),v.2.foldr (watch d) .empty),v.2) := by
  let x := walk (LucasBridge.engine d m false) (s,none,none) l
  have f := forward d m a b (c,i,j) s l
  have t : readR d m (.inl (packF d a b x.1.1)) = (packR d m a b x.1,.empty) := by
    change (turn _ _ _,_) = _
    rw [turn_eq,show (x.1.1,none,none) = x.1 from Prod.ext rfl f.2.symm]
  have h := backward d m a b (c,i,j) _ _ _ t (Sweep.flip x.2)
  have g := LucasWatch.attached (LucasBridge.engine d m) (watch d) (s,none,none) Small.empty l
  have front0 (cs : List (Col K)) (q : LucasThin.Control K) :
      walk (LucasWatch.attach (LucasBridge.engine d m) (watch d) false) (q,Small.empty) cs =
        let v := walk (LucasBridge.engine d m false) q cs
        ((v.1,Small.empty),v.2) := by
    induction cs generalizing q with
    | nil => rfl
    | cons u cs ih =>
      simp only [walk,LucasWatch.attach,Bool.false_eq_true,ite_false] at ih ⊢
      rw [ih]
  rw [both,front0] at g
  have hp := congrArg Prod.fst h
  have ho := congrArg Prod.snd h
  have gp := congrArg Prod.fst g
  have go := congrArg Prod.snd g
  dsimp only [x] at hp ho gp go
  dsimp only
  rw [both,f.1]
  dsimp only [unloadMore]
  have ep := congrArg Prod.fst hp
  have rp := congrArg Prod.snd hp
  dsimp only at ep rp
  simp only [ep,rp,ho,gp,go,drainLow_eq]
  simp

abbrev unload (d : Codec K) (m : Mode) (p : Payload K) := unloadMore [] d m p

theorem simulate (d : Codec K) (m : Mode) (a b c i j : Col K)
    (s : LucasPair.State K) (l : List (Col K)) :
    let y := both (run d m) ((c,i,j),.inl (packF d a b s)) l
    let v := both (LucasBridge.engine d m) (s,none,none) l
    (unload d m y.1,y.2) = ((finish d () m v.1 [a,b,c,i,j],v.2.foldr (watch d) .empty),v.2) :=
  simulateMore [] d m a b c i j s l

def beginAt (d : Codec K) (_ : Mode) (l : List (Col K)) (q : LucasThin.Control K) : Payload K :=
  match l with
  | [a,b,c,i,j] => ((c,i,j),.inl (packF d a b q.1))
  | _ => let z := d (0,0,0,false); ((z,z,z),.inl (packF d z z q.1))

abbrev five (K : ℕ) : LucasPhase.Driver K where
  len := 5
  Payload := Payload K
  beginAt := beginAt
  run := run
  unload := unload
  correct := by
    rintro d m l ⟨s,w⟩ r hl (rfl : w = _)
    rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨i,_|⟨j,_|⟨u,l⟩⟩⟩⟩⟩⟩ <;> simp at hl
    exact simulate d m a b c i j s r

end BitRace.EF.Criterion.LucasLive
