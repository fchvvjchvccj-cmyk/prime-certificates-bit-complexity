import LucasWatch

/-!
将两次 K 位蒙哥马利约化合在一次往返中。第一趟产生的第 j+1 列
已确定中间帧的第 j 列，故第二趟可延迟一列启动。栈上仍恰好 N 列。
-/

namespace BitRace.EF.Criterion.LucasPair

open BitRace.Replay Sweep MulDigit LucasSweep

variable {K N i n x : ℕ}
abbrev Col (K : ℕ) := Column (bits K)
abbrev Core := Mont.State

def value (d : Codec K) (c : Col K) := (d.symm c).1
def acc (d : Codec K) (c : Col K) := (d.symm c).2.2.1

/-- 未结束的逻辑轮在回程中只替换累积量这一轨。 -/
def put (d : Codec K) (c : Col K) (t : Digit K) :=
  let (y,p,_,m) := d.symm c
  d (y,p,t,m)

/-- 逻辑轮结束时直接生成下一次平方的输入列，其他轮只做右移。 -/
def relay (reset : Bool) (d : Codec K) (c : Col K) (t : Digit K) :=
  if reset then d (t,(d.symm c).2.1,0,false) else put d c t

private def slide (reset : Bool) (d : Codec K) (top : Digit K) (a : Col K) :
    List (Col K) → List (Col K)
  | [] => [relay reset d a top]
  | b :: l => relay reset d a (acc d b) :: slide reset d top b l

private def ret (d : Codec K) (q : Core K) (l : List (Col K)) :=
  let r := walk (step d true) q (Sweep.flip l)
  (r.1,Sweep.flip r.2)

private theorem ret_cons (d : Codec K) (q : Core K) (a : Col K) (l : List (Col K)) :
    ret d q (a :: l) =
      let v := ret d q l
      let w := back v.1 (d.symm a)
      (w.1, d w.2 :: v.2) := by
  have endStep (s : Core K) (cs : List (Col K)) :
      walk (step d true) s (cs ++ [revCol a]) =
        let u := walk (step d true) s cs
        let v := step d true u.1 (revCol a)
        (v.1,u.2 ++ [v.2]) := by
    induction cs generalizing s with
    | nil => rfl
    | cons c cs ih => simp only [List.cons_append,walk,ih]
  simp only [ret,Sweep.flip,List.map_cons,List.reverse_cons,endStep]
  simp [step,Mont.rev_rev]

private theorem ret_mark (d : Codec K) (q : Core K) (l : List (Col K)) :
    (ret d q l).1.mark = q.mark := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [ret_cons]
    exact ih

private theorem ret_acc (d : Codec K) (q : Core K) (a : Col K) (l : List (Col K)) :
    digit K (ret d q (a :: l)).1.carry.val = acc d a := by
  rw [ret_cons]
  apply Fin.ext
  exact Nat.mod_eq_of_lt (acc d a).isLt

private theorem ret_slide (reset : Bool) (d : Codec K) (q : Core K) (hm : q.mark = reset)
    (a : Col K) (l : List (Col K)) :
    (ret d q (a :: l)).2 = slide reset d (digit K q.carry.val) a l := by
  have h (b : Col K) (cs : List (Col K)) :
      (ret d q (b :: cs)).2 =
        relay reset d b (digit K (ret d q cs).1.carry.val) :: (ret d q cs).2 := by
    rw [ret_cons]
    cases reset <;> simp [back,Mont.back,relay,put,ret_mark,hm]
  induction l generalizing a with
  | nil => rw [h]; rfl
  | cons b l ih =>
    rw [h,ret_acc,ih,slide]

noncomputable section

/-- second 为空表示首次启动，要从第二个输入块取得乘数。
    plain 专门处理奇数长度的尾轮。 -/
inductive State (K : ℕ) where
  | plain (p : Core K)
  | start (p : Core K) (second : Option (Core K))
  | lag (p : Core K) (a : Col K) (second : Option (Core K))
  | rev (p : Core K) (a : Col K)
  deriving Fintype

end

def core : State K → Core K
  | .plain p | .start p _ | .lag p _ _ | .rev p _ => p

def frontWith (reset : Bool) (d : Codec K) : Rule (State K) (bits K)
  | .plain p, c =>
    let u := step d false p c
    (.plain u.1,u.2)
  | .start p r, c =>
    let u := step d false p c
    (.lag u.1 u.2 r,c)
  | .lag p a r, c =>
    let u := step d false p c
    let q := r.getD (boot false (value d c))
    let v := step d false q (relay reset d a (acc d u.2))
    (.lag u.1 u.2 (some v.1), v.2)
  | .rev p a, c => (.rev p a,c)

/-- 最后一列用第一轮终进位补足。只有单列的首轮不启动第二轮。 -/
def flushWith (reset : Bool) (d : Codec K) : State K → Core K × Col K
  | .lag p a (some q) => step d false q (relay reset d a (digit K p.carry.val))
  | .lag p a none | .rev p a => (p,a)
  | .plain p | .start p _ => (p,d (0,0,0,false))

def rearWith (reset : Bool) (d : Codec K) : Rule (State K) (bits K) := fun s c =>
  match s with
  | .plain p =>
    let u := step d true p c
    (.plain u.1,u.2)
  | _ =>
    let (p,a) := flushWith reset d s
    let u := step d true p (revCol a)
    (.rev u.1 (revCol c),u.2)

def ruleWith (reset : Bool) (d : Codec K) (dir : Bool) := if dir then rearWith reset d else frontWith reset d

/-- 以原来的单轮机为语义基准。 -/
def resultWith (reset : Bool) (d : Codec K) (s : State K) (l : List (Col K)) :=
  let w := both (ruleWith reset d) s l
  (core w.1,w.2)

private theorem pipeline (reset : Bool) (d : Codec K) (cs : List (Col K)) (p q : Core K) (a : Col K) :
    let u := walk (step d false) p cs
    let v := walk (step d false) q (slide reset d (digit K u.1.carry.val) a u.2)
    let w := walk (frontWith reset d) (.lag p a (some q)) cs
    let f := flushWith reset d w.1
    (∃ r b s, w.1 = .lag r b s) ∧ f.1 = v.1 ∧ w.2 ++ [f.2] = v.2 := by
  induction cs generalizing p q a with
  | nil => exact ⟨⟨_,_,_,rfl⟩,rfl,rfl⟩
  | cons c cs ih =>
    let u := step d false p c
    let v := step d false q (relay reset d a (acc d u.2))
    have h : frontWith reset d (.lag p a (some q)) c = (.lag u.1 u.2 (some v.1),v.2) := rfl
    simp only [walk,h,slide,List.cons_append,List.cons.injEq]
    obtain ⟨ha,hb,hc⟩ := ih u.1 v.1 u.2
    exact ⟨ha,hb,rfl,hc⟩

private theorem shifted (reset : Bool) (d : Codec K) (l : List (Col K)) (s : State K)
    (hs : ∀ p, s ≠ .plain p) (dummy : Col K) :
    let w := walk (rearWith reset d) s (l ++ [dummy])
    let v := walk (step d true) (flushWith reset d s).1 (revCol (flushWith reset d s).2 :: l)
    (core w.1,w.2) = v := by
  have hs' (s : State K) (h : ∀ p, s ≠ .plain p) (a : Col K) :
      rearWith reset d s a =
        let u := step d true (flushWith reset d s).1 (revCol (flushWith reset d s).2)
        (.rev u.1 (revCol a),u.2) := by
    cases s with
    | plain p => exact (h p rfl).elim
    | _ => rfl
  induction l generalizing s with
  | nil => simp only [List.nil_append,walk,hs' s hs,core]
  | cons a l ih =>
    let u := step d true (flushWith reset d s).1 (revCol (flushWith reset d s).2)
    have h := ih (.rev u.1 (revCol a)) (by simp)
    simp only [flushWith,Mont.rev_rev] at h
    simp only [List.cons_append,walk,hs' s hs]
    exact congrArg (fun r => (r.1,u.2 :: r.2)) h

private theorem restore (reset : Bool) (d : Codec K) (l : List (Col K)) (s : State K)
    (hs : ∀ p, s ≠ .plain p) (dummy : Col K) :
    let w := walk (rearWith reset d) s (Sweep.flip (dummy :: l))
    (core w.1,Sweep.flip w.2) = ret d (flushWith reset d s).1 (l ++ [(flushWith reset d s).2]) := by
  have h := shifted reset d (Sweep.flip l) s hs (revCol dummy)
  have ha : Sweep.flip (dummy :: l) = Sweep.flip l ++ [revCol dummy] := by simp [Sweep.flip]
  have hb (a : Col K) : Sweep.flip (l ++ [a]) = revCol a :: Sweep.flip l := by simp [Sweep.flip]
  dsimp only
  rw [ha,ret,hb]
  exact congrArg (fun r => (r.1,Sweep.flip r.2)) h

theorem doubleWith (reset : Bool) (d : Codec K) (p q : Core K) (c : Col K) (cs : List (Col K))
    (hm : (both (step d) p (c :: cs)).1.mark = reset) :
    resultWith reset d (.start p (some q)) (c :: cs) =
      both (step d) q (both (step d) p (c :: cs)).2 := by
  let a := step d false p c
  let u := walk (step d false) a.1 cs
  let w := walk (frontWith reset d) (.lag a.1 a.2 (some q)) cs
  change (ret d u.1 (a.2 :: u.2)).1.mark = reset at hm
  rw [ret_mark] at hm
  obtain ⟨⟨r,b,s,he⟩,hp,hl⟩ := pipeline reset d cs a.1 q a.2
  have hs (z : Core K) : w.1 ≠ .plain z := by rw [show w.1 = _ from he]; simp
  let z := walk (rearWith reset d) w.1 (Sweep.flip (c :: w.2))
  change (core z.1,Sweep.flip z.2) = both (step d) q (ret d u.1 (a.2 :: u.2)).2
  have hr := restore reset d w.2 w.1 hs c
  refine hr.trans ?_
  rw [ret_slide reset d u.1 hm]
  change ret d (flushWith reset d w.1).1 (w.2 ++ [(flushWith reset d w.1).2]) = _
  unfold w
  rw [hp,hl]
  rfl

abbrev front (d : Codec K) := frontWith false d
abbrev flush (d : Codec K) := flushWith false d
abbrev rear (d : Codec K) := rearWith false d
abbrev rule (d : Codec K) := ruleWith false d
abbrev result (d : Codec K) := resultWith false d

theorem plain (d : Codec K) (q : Core K) (l : List (Col K)) :
    result d (.plain q) l = both (step d) q l := by
  have hw (dir : Bool) (p : Core K) (cs : List (Col K)) :
      walk (rule d dir) (.plain p) cs =
        let v := walk (step d dir) p cs
        (.plain v.1,v.2) := by
    induction cs generalizing p with
    | nil => rfl
    | cons a cs ih =>
      have h : rule d dir (.plain p) a =
          (.plain (step d dir p a).1,(step d dir p a).2) := by cases dir <;> rfl
      simp only [walk,h,ih]
  simp only [result,resultWith,both,hw,core]

theorem double (d : Codec K) (p q : Core K) (c : Col K) (cs : List (Col K))
    (hm : (both (step d) p (c :: cs)).1.mark = false) :
    result d (.start p (some q)) (c :: cs) =
      both (step d) q (both (step d) p (c :: cs)).2 :=
  doubleWith false d p q c cs hm

theorem first (d : Codec K) (p : Core K) (a b : Col K) (cs : List (Col K)) :
    result d (.start p none) (a :: b :: cs) =
      result d (.start p (some (boot false (value d b)))) (a :: b :: cs) := by
  rfl

theorem singleton (d : Codec K) (p : Core K) (a : Col K) :
    result d (.start p none) [a] = both (step d) p [a] := by
  let u := step d false p a
  exact restore false d [] (.lag u.1 u.2 none) (by simp) a

/-- 回扫锁存热点上方的一个数位。热点在最高位时，下一组只能运行一轮。 -/
abbrev Look (K : ℕ) := Option (Digit K) × Option (Digit K)

def observe (d : Codec K) (c : Col K) (s : Look K) : Look K :=
  let (y,_,_,h) := d.symm c
  (some y, if h then s.1 else s.2)

def look (d : Codec K) (l : List (Col K)) :=
  (l.foldr (observe d) (none,none)).2

private theorem see (e : Full K) (d : Codec K) (x y n t : ℕ) (hi : i < N) :
    look d ((rows e N x y n t (2^i)).map (LucasSweep.pack e d false)) =
      if i+1 < N then some (digit K (y/(2^K)^(i+1))) else none := by
  induction N generalizing x y n t i with
  | zero => omega
  | succ N ih =>
    cases i with
    | zero =>
      cases N <;> simp [look,rows,observe,LucasSweep.pack,lane]
    | succ i =>
      have h := ih (x/2^K) (y/2^K) (n/2^K) (t/2^K) (i := i) (by omega)
      unfold look at h ⊢
      simp only [rows,List.map_cons,List.foldr_cons,observe,LucasSweep.pack,lane,
        Equiv.symm_apply_apply,pow_succ' 2,Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ (show 0 < 2 by decide),Nat.zero_ne_one,decide_false,ite_false,Bool.false_eq_true]
      simpa only [pow_succ' 2,Nat.succ_lt_succ_iff,pow_succ' (2^K),← Nat.div_div_eq_div_mul] using h

def resume (p : Core K) (s : Option (Digit K)) : State K :=
  match s with
  | none => .plain (boot false p.prior)
  | some b => .start (boot false p.prior) (some (boot false b))

def initial (K : ℕ) : State K := .start (boot true 0) none

def sched (K N x i : ℕ) : State K :=
  if i = 0 then initial K
  else if i+1 < N then .start (LucasSweep.init K x i) (some (LucasSweep.init K x (i+1)))
  else .plain (LucasSweep.init K x i)

theorem resume_eq (e : Full K) (d : Codec K) (p : Core K) (hi : i < N)
    (hz : i ≠ 0) (hp : boot false p.prior = LucasSweep.init K x i) :
    resume p (look d (LucasSweep.input e d N x n i)) = sched K N x i := by
  rw [LucasSweep.input,ite_eq_right hz,Mont.frame,see e d _ _ _ _ hi,sched,ite_eq_right hz]
  split <;> simp [resume,hp,LucasSweep.init]

private theorem runTwo (e : Full K) (d : Codec K) (hi : i+1 < N)
    (hm : (both (step d) (LucasSweep.init K x i) (LucasSweep.input e d N x n i)).1.mark = false) :
    result d (sched K N x i) (LucasSweep.input e d N x n i) =
      both (step d) (LucasSweep.init K x (i+1))
        (both (step d) (LucasSweep.init K x i) (LucasSweep.input e d N x n i)).2 := by
  by_cases hz : i = 0
  · subst i
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [sched,ite_true,initial,LucasSweep.input,ready,LucasSweep.init,decide_true,
      zero_add,Nat.one_ne_zero,ite_false,decide_false,pow_one] at hm ⊢
    rw [first]
    simp only [value,Equiv.symm_apply_apply]
    exact double _ _ _ _ _ hm
  rw [sched,ite_eq_right hz,ite_eq_left hi]
  have hl : (LucasSweep.input e d N x n i).length = N := by
    rw [LucasSweep.input,ite_eq_right hz,Mont.frame,List.length_map,length_rows]
  cases h : LucasSweep.input e d N x n i with
  | nil => rw [h,List.length_nil] at hl; omega
  | cons a l => rw [h] at hm; exact double _ _ _ _ _ hm

private theorem runLast (e : Full K) (d : Codec K) (hi : i+1 = N) :
    result d (sched K N x i) (LucasSweep.input e d N x n i) =
      both (step d) (LucasSweep.init K x i) (LucasSweep.input e d N x n i) := by
  by_cases hz : i = 0
  · subst i
    subst N
    simp only [LucasSweep.input,ite_true,ready,sched,initial]
    exact singleton d (boot true 0) _
  rw [sched,ite_eq_right hz,ite_eq_right (by omega : ¬i+1<N),plain]

theorem groupStep (e : Full K) (d : Codec K)
    (hn : 0 < n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n) (hi : i < N) :
    let w := result d (sched K N x i) (LucasSweep.input e d N x n i)
    (LucasSweep.input e d N x n i).length = N ∧
    (if i+2 < N then w.1.mark = false ∧
        resume w.1 (look d w.2) = sched K N x (i+2) ∧ w.2 = LucasSweep.input e d N x n (i+2)
     else w.1.mark = true ∧ w.2 = ready d N (Mont.running K n x x N) n) := by
  obtain ⟨hl,hs⟩ := trajectoryStep e d hn hR hx hi
  refine ⟨hl,?_⟩
  by_cases h : i+1=N
  · rw [ite_eq_left h] at hs
    rw [ite_eq_right (by omega : ¬i+2<N),runLast e d h]
    exact hs
  rw [ite_eq_right h] at hs
  have hj : i+1<N := by omega
  rw [runTwo e d hj hs.1,hs.2.2]
  obtain ⟨_,hw⟩ := trajectoryStep e d hn hR hx hj
  split
  next hlt =>
    rw [ite_eq_right (by omega : ¬i+1+1=N)] at hw
    refine ⟨hw.1,?_,hw.2.2⟩
    rw [hw.2.2]
    exact resume_eq e d _ hlt (by omega) hw.2.1
  next =>
    rw [ite_eq_left (by omega : i+1+1=N)] at hw
    exact hw

def trips (N : ℕ) := (N+1)/2
def price (K N : ℕ) := trips N * cost (bits K) N

theorem price_eq (K N : ℕ) : price K N = ((N+1)/2)*((12*K+8)*N+4) := by
  unfold price trips cost bits
  ring

theorem saved (K N : ℕ) :
    LucasSweep.bill K N = price K N + (N/2)*cost (bits K) N := by
  unfold LucasSweep.bill price trips
  rw [← add_mul,show (N+1)/2+N/2=N by omega]

theorem runTrajectory (d : Codec K) (hN : 0 < N) (hn : 0 < n)
    (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (G : State K → List (Col K) → ℕ → Prop)
    (one : ∀ q l t, l.length = N →
      let w := result d q l
      (w.1.mark = true → w.2 = ready d N (Mont.running K n x x N) n ∧ t = 0) →
      (w.1.mark = false → G (resume w.1 (look d w.2)) w.2 t) →
      G q l (cost (bits K) N + t)) :
    G (initial K) (ready d N x n) (price K N) := by
  obtain ⟨e⟩ := MulDigit.codec_exists K
  suffices aux : ∀ i, i < N → G (sched K N x i) (LucasSweep.input e d N x n i)
      (trips (N-i)*cost (bits K) N) by
    simpa only [sched,LucasSweep.input,ite_true,Nat.sub_zero,price] using aux 0 hN
  intro i hi
  induction hi' : N-i using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    obtain ⟨hl,hw⟩ := groupStep e d hn hR hx hi
    rw [show trips j = 1+trips (N-(i+2)) by unfold trips; omega,add_mul,one_mul]
    apply one _ _ _ hl
    · intro hm
      split at hw
      next => simp [hm] at hw
      next => exact ⟨hw.2,by rw [show trips (N-(i+2)) = 0 by unfold trips; omega,zero_mul]⟩
    · intro hm
      split at hw
      next he =>
        rw [hw.2.1,hw.2.2]
        exact ih (N-(i+2)) (by omega) (i := i+2) he rfl
      next => simp [hm] at hw


open LucasWatch (Verdict Small attach attached watch hit expand watch_correct used flags)

abbrev Place (K : ℕ) := PC ((State K × Look K) × Small K) (bits K)
def enter (s : State K) : Place K := .enter false ((s,(none,none)),.empty)
def beginAt (K : ℕ) := enter (initial K)

def engine (d : Codec K) := attach (attach (rule d) (observe d)) (watch d)

variable {S : Type} {P : S → Cmd S} {d : Codec K} {ι : Place K → S}
    {exit : Verdict → S} {u a b : Bits} {tree : Tree}

structure Wired (P : S → Cmd S) (d : Codec K) (ι : Place K → S) (exit : Verdict → S) :
    Prop where
  inside : Connected P (engine d) ι
  next : ∀ q l s, ι (.done ((q,l),s)) =
    if (core q).mark then exit (hit (expand s)) else ι (enter (resume (core q) l.2))

def wire (exit : Verdict → S) : Place K → Place K ⊕ S
  | .done ((q,l),s) => if (core q).mark then .inr (exit (hit (expand s)))
    else .inl (enter (resume (core q) l.2))
  | p => .inl p

def moduleCode (d : Codec K) (exit : Verdict → S) (next : S → Cmd (Place K ⊕ S)) :
    Place K ⊕ S → Cmd (Place K ⊕ S)
  | .inl p => command (engine d) (wire exit) p
  | .inr s => next s

theorem module_wired (d : Codec K) (exit : Verdict → S) (next : S → Cmd (Place K ⊕ S)) :
    Wired (moduleCode d exit next) d (wire exit) (fun v => .inr (exit v)) := by
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro p hp
  cases p with
  | done q => exact (hp q rfl).elim
  | _ => rfl

/-- 保持旧帧和冗余代表。只做平方时不要求符号观察器的额外上界。 -/
theorem raw (h : Wired P d ι exit) (hN : 0 < N)
    (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (r : ∀ z : ℕ, z < 2*n → (2^K)^N*z ≡ x*x [MOD n] →
      Runs P (exit (hit (expand ((ready d N z n).foldr (watch d) .empty)))) u
        (stack (ready d N z n) a) b tree) :
    Runs P (ι (beginAt K)) u (stack (ready d N x n) a) b (timed (price K N) tree) := by
  obtain ⟨hl,hc⟩ := Mont.redc ho hR hx hx
  refine LucasPair.runTrajectory d hN (by omega) hR hx
    (fun q l t => Runs P (ι (enter q)) u (stack l a) b (timed t tree)) ?_
  intro q l t hl' w last more
  rw [timed_add,← hl']
  apply both_runs h.inside (q := ((q,(none,none)),Small.empty))
  rw [engine,attached,attached,h.next]
  split
  next he =>
    obtain ⟨hw,ht⟩ := last he
    rw [show (both (rule d) q l).2 = _ from hw,ht]
    exact r _ hl hc
  next he => exact more (Bool.eq_false_iff.mpr he)

/-- 复用第十轮的带符号检查循环，费用换成配对后的实际指令数。 -/
theorem checked (h : Wired P d ι exit) (hk : 5 ≤ K) (hN : 0 < N) (ho : Odd n)
    (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n) :
    LucasWatch.Checked P d (ι (beginAt K)) exit n N (price K N) := by
  intro x u a b tree hx r
  apply raw h hN ho hR hx
  intro z hl hz
  exact r z hl hz _ (watch_correct d hk hR hu hl)

def total (K N L : ℕ) := L*(price K N + 1)

theorem batch {v extra : ℕ} {out : S} (h : Wired P d ι exit)
    (hg : ∀ f, P (exit f) = .getB (choose (ι (beginAt K)) out))
    (hN : 0 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^(extra+1)) [MOD n] →
      Runs P out u (stack (ready d N z n) a) b tree) :
    Runs P (ι (beginAt K)) u (stack (ready d N x n) a) (tape extra b)
      (timed (LucasPair.total K N (extra+1)) tree) := by
  induction extra generalizing x v with
  | zero =>
    rw [LucasPair.total,zero_add,one_mul,timed_add]
    apply raw h hN ho hR hx
    intro z hl hz
    rw [timed_succ]
    exact .getB (hg _) (r z hl (by simpa using LucasWatch.liftSquare ho hv hz))
  | succ j ih =>
    rw [show LucasPair.total K N (j+1+1) = price K N + (LucasPair.total K N (j+1)+1)
      by unfold LucasPair.total; ring,timed_add]
    apply raw h hN ho hR hx
    intro z hl hz
    rw [timed_succ,tape,List.replicate_succ,List.cons_append]
    apply Runs.getB (hg _)
    apply ih hl (LucasWatch.liftSquare ho hv hz)
    intro z' hl' hz'
    apply r z' hl'
    rw [pow_succ' 2 (j+1),pow_mul]
    exact hz'

/-- 三种控制带策略共用同一个有限程序模板。 -/
abbrev Address (K : ℕ) (S : Type) := Place K ⊕ (Verdict ⊕ S)
def gate (K : ℕ) (S : Type) (v : Verdict) : Address K S := .inr (.inl v)
def entry (K : ℕ) (S : Type) : Address K S := wire Sum.inl (beginAt K)
def driver (d : Codec K) (jump : Verdict → Option Bool → Address K S)
    (next : S → Cmd (Address K S)) : Address K S → Cmd (Address K S) :=
  moduleCode d Sum.inl (fun p => match p with
    | .inl f => .getB (jump f)
    | .inr s => next s)

theorem driver_wired (d : Codec K) (jump : Verdict → Option Bool → Address K S)
    (next : S → Cmd (Address K S)) :
    Wired (driver d jump next) d (wire Sum.inl) (gate K S) ∧
      ∀ f, driver d jump next (gate K S f) = .getB (jump f) := by
  refine ⟨?_,fun _ => rfl⟩
  unfold driver gate
  apply module_wired


/-- 实例化清带版检查循环。帧尾和原有的两个栈底保持不变。 -/
def cleanCode (d : Codec K) (out : Verdict → S) (next : S → Cmd (Address K S)) :=
  driver d (LucasWatch.cleanRoute (entry K S) (gate K S)
    (fun v => .inr (.inr (out v)))) next

theorem cleanRun {v extra : ℕ} (d : Codec K) (out : Verdict → S)
    (next : S → Cmd (Address K S)) (hk : 5 ≤ K) (hN : 0 < N)
    (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^used n v extra) [MOD n] →
      Runs (cleanCode d out next) (.inr (.inr (out (flags n (v^(2^used n v extra)))))) u
        (stack (ready d N z n) a) b tree) :
    Runs (cleanCode d out next) (entry K S) u (stack (ready d N x n) a) (tape extra b)
      (timed (used n v extra * price K N + (extra+1)) tree) := by
  let dest : Verdict → Address K S := fun v => .inr (.inr (out v))
  obtain ⟨h,hg⟩ := driver_wired d (LucasWatch.cleanRoute (entry K S) (gate K S) dest) next
  exact LucasWatch.untilCleanOf (out := dest) (checked h hk hN ho hR hu) hg ho hx hv r

/-- 任意固定深度的实验排程。只有深度二已在上文证明真实程序实现。 -/
def model (g K N L : ℕ) :=
  L*(((N+g-1)/g)*cost (bits K) N + 1)

theorem depth_two (K N L : ℕ) : model 2 K N L = LucasPair.total K N L := by
  unfold model LucasPair.total price trips
  rw [show N+2-1=N+1 by omega]

/-- 每组至多 g 轮且支付整帧往返的排程，在足够长的平方链上仍然超支。 -/
theorem fixed_depth {g L b : ℕ} (hg : 0 < g) (hb : 0 < b)
    (hfit : b ≤ K*N) (hL : 15*g*K < 276*L) :
    15*b^2 < 23*model g K N L := by
  have hc : N ≤ g*((N+g-1)/g) := by
    have := Nat.mod_add_div (N+g-1) g
    have := Nat.mod_lt (N+g-1) hg
    omega
  have hp : 0 < K*N^2 := by
    rw [sq, ← mul_assoc]
    exact Nat.mul_pos (by omega) (Nat.pos_of_mul_pos_left (by omega : 0 < K*N))
  apply Nat.lt_of_mul_lt_mul_left (a := g)
  calc
    g*(15*b^2) ≤ g*(15*(K*N)^2) := by gcongr
    _ = 15*g*K*(K*N^2) := by ring
    _ < 276*L*(K*N^2) := Nat.mul_lt_mul_of_pos_right hL hp
    _ = 23*L*(N*(12*K*N)) := by ring
    _ ≤ 23*L*(g*((N+g-1)/g)*cost (bits K) N) := by
      have hh : 12*K*N ≤ cost (bits K) N := by unfold cost bits; nlinarith
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hc hh)
    _ ≤ g*(23*model g K N L) := by
      unfold model
      nlinarith only [Nat.zero_le (g*L)]

theorem over_budget {L b : ℕ} (hb : 0 < b) (hfit : b ≤ K*N) (hL : 30*K < 276*L) :
    15*b^2 < 23*LucasPair.total K N L := by
  rw [← depth_two]
  exact fixed_depth (by decide) hb hfit hL

/-- 只要实际执行 1804 次配对平方，就已支付至少 902 次原全宽平方。 -/
theorem charge {j : ℕ} (hj : 1804 ≤ j) (K N : ℕ) :
    902*LucasSweep.bill K N ≤ j*price K N := by
  have hh : LucasSweep.bill K N ≤ 2*price K N := by
    unfold LucasSweep.bill price trips
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ 902*(2*price K N) := Nat.mul_le_mul_left _ hh
    _ = 1804*price K N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hj

theorem limit_16384 (L : ℕ) :
    23*LucasPair.total 16384 9 L ≤ 15*131072^2 ↔ L ≤ 1266 := by
  rw [LucasPair.total,price_eq]
  norm_num
  omega

end BitRace.EF.Criterion.LucasPair
