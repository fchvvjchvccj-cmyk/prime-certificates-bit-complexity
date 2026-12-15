import LucasCache

/-! 两列驻留时按阶段存储。双轮去程的占位列和下一列的低块不影响
    输出与调度，单轮收尾保留完整前缀，但只携带一个核心状态。 -/

namespace BitRace.EF.Criterion.LucasThin

open BitRace.Replay Sweep MulDigit LucasSweep LucasPair LucasBridge
open LucasCache (span keep unpack Slot)

variable {K N : ℕ} {S : Type} {a b u : Bits} {tree : Tree}

abbrev Control (K : ℕ) := LucasPair.State K × Look K
abbrev Thin (K : ℕ) := Digit K × Digit K × Bool
abbrev Stored (K : ℕ) :=
  ((Thin K × LucasPair.State K) ⊕ (Slot K 2 × Core K)) × Look K

def compact (d : Codec K) (l : List (Col K)) : Thin K :=
  match l with
  | _::c::_ => let (y,p,_,m) := d.symm c; (y,p,m)
  | _ => (0,0,false)

def expand (d : Codec K) (t : Thin K) :=
  [d (0,0,0,false),d (t.1,t.2.1,0,t.2.2)]

def save (d : Codec K) (l : List (Col K)) (q : Control K) : Stored K :=
  match q.1 with
  | .plain p => (.inr (keep 2 l,p),q.2)
  | s => (.inl (compact d l,s),q.2)

def get (z : Stored K) : Control K :=
  match z.1 with
  | .inl (_,s) => (s,z.2)
  | .inr (_,p) => (.plain p,z.2)

def storedCols (d : Codec K) (z : Stored K) : List (Col K) :=
  match z.1 with
  | .inl (t,_) => expand d t
  | .inr (l,_) => l.val

def engine (d : Codec K) (m : Mode) (dir : Bool) : Rule (Stored K) (bits K) :=
  fun z c =>
    let v := LucasBridge.engine d m dir (get z) c
    ((match z.1 with
      | .inl (t,_) => Sum.inl (t,v.1.1)
      | .inr (l,_) => Sum.inr (l,core v.1.1),v.1.2),v.2)

private theorem act (d : Codec K) (m : Mode) (dir : Bool) (l : List (Col K))
    (q : Control K) (c : Col K) :
    engine d m dir (save d l q) c =
      let v := LucasBridge.engine d m dir q c
      (save d l v.1,v.2) := by
  obtain ⟨s,k⟩ := q
  cases s <;> cases dir <;> rfl

private theorem line (d : Codec K) (m : Mode) (dir : Bool) (l : List (Col K))
    (q : Control K) (cs : List (Col K)) :
    walk (engine d m dir) (save d l q) cs =
      let v := walk (LucasBridge.engine d m dir) q cs
      (save d l v.1,v.2) := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih => simp only [walk,act,ih]

theorem high (d : Codec K) (m : Mode) (l : List (Col K))
    (q : Control K) (cs : List (Col K)) :
    both (engine d m) (save d l q) cs =
      let y := both (LucasBridge.engine d m) q cs
      (save d l y.1,y.2) := by
  simp only [both,line]

def finish (d : Codec K) (out : S) (m : Mode) (q : Control K) (l : List (Col K)) :=
  let z := walk (LucasBridge.engine d m true) q (Sweep.flip l)
  (LucasBridge.wire out m (.done z.1),Sweep.flip z.2)

/-- 回程只通过最终帧、标记和下一乘数影响后继。 -/
private theorem last (d : Codec K) (out : S) (m : Mode) (p : Core K) (lk : Look K)
    (y n z : Digit K) (flag : Bool) (a b : Col K) :
    finish d out m (.rev p (d (y,n,z,flag)),lk) [a] =
    finish d out m (.rev p (d (y,n,0,flag)),lk) [b] := by
  simp only [finish,Sweep.flip,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
    List.nil_append,walk,LucasBridge.engine,LucasWatch.attach,ruleWith,ite_true,rearWith,
    flushWith,LucasSweep.step,Mont.rev_rev,Equiv.symm_apply_apply,LucasSweep.back,Mont.back,
    LucasBridge.wire,core,LucasBridge.after,resume]

private theorem change_pair (d : Codec K) (out : S) (m : Mode) (q : Control K)
    (hq : ∀ p, q.1 ≠ .plain p) (a b : Col K) (y n z : Digit K) (flag : Bool) :
    finish d out m q [a,d (y,n,z,flag)] =
    finish d out m q [b,d (y,n,0,flag)] := by
  let v := flushWith (decide (m = Mode.cross)) d q.1
  let r := LucasSweep.step d true v.1 (revCol v.2)
  let lk := LucasPair.observe d (revCol r.2) q.2
  have h (x : Col K) (t : Digit K) :
      finish d out m q [x,d (y,n,t,flag)] =
        let s := finish d out m (.rev r.1 (d (y,n,t,flag)),lk) [x]
        (s.1,s.2 ++ [revCol r.2]) := by
    have aux (w : Col K) : LucasBridge.engine d m true q (revCol w) =
        ((.rev r.1 w,lk),r.2) := by
      obtain ⟨s,o⟩ := q
      cases s with
      | plain p => exact (hq p rfl).elim
      | _ => simp only [LucasBridge.engine,LucasWatch.attach,ruleWith,ite_true,rearWith,
          Mont.rev_rev,lk,r,v]
    simp only [finish,Sweep.flip,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,walk,aux]
  rw [h,h,last d out m r.1 lk y n z flag a b]

theorem restore (d : Codec K) (out : S) (m : Mode) (q : Control K)
    (l : List (Col K)) (hl : l.length = 2) :
    finish d out m (get (save d l q)) (storedCols d (save d l q)) = finish d out m q l := by
  obtain ⟨s,k⟩ := q
  rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩ <;> simp at hl
  obtain ⟨⟨y,n,z,f⟩,rfl⟩ := d.surjective b
  cases s with
  | plain p => rfl
  | _ =>
    simp only [save,get,storedCols,expand,compact,Equiv.symm_apply_apply]
    exact (change_pair d out m _ (by simp) a _ y n z f).symm

/-- 低位驻留的统一接口。去程后保存前缀，后缀可独立执行，
    回程结束时只要求输出和调度一致。 -/
structure Device (K : ℕ) where
  len : ℕ
  Mem : Type
  store : Codec K → List (Col K) → Control K → Mem
  tick : Codec K → Mode → Bool → Rule Mem (bits K)
  close : {T : Type} → Codec K → T → Mode → Mem → Addr K T × List (Col K)
  single : ∀ d m dir l q c, tick d m dir (store d l q) c =
    let y := LucasBridge.engine d m dir q c
    (store d l y.1,y.2)
  lower : ∀ {T : Type} (d : Codec K) (out : T) m q l, l.length = len →
    close d out m (store d l q) = finish d out m q l

abbrev two (K : ℕ) : Device K where
  len := 2
  Mem := Stored K
  store := save
  tick := engine
  close := fun d out m q => finish d out m (get q) (storedCols d q)
  single := act
  lower := restore

namespace Device

variable (B : Device K)

private theorem line (d : Codec K) (m : Mode) (dir : Bool) (l : List (Col K))
    (q : Control K) (cs : List (Col K)) :
    walk (B.tick d m dir) (B.store d l q) cs =
      let v := walk (LucasBridge.engine d m dir) q cs
      (B.store d l v.1,v.2) := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih => simp only [walk,B.single,ih]

theorem upper (d : Codec K) (m : Mode) (l : List (Col K))
    (q : Control K) (cs : List (Col K)) :
    both (B.tick d m) (B.store d l q) cs =
      let y := both (LucasBridge.engine d m) q cs
      (B.store d l y.1,y.2) := by
  simp only [both,B.line]

/-- 增加一列驻留。去程只缓存这一列，回程先消费它，
    剩下的低位仍由原来的压缩控制器收尾。 -/
abbrev extend : Device K where
  len := B.len+1
  Mem := Col K × B.Mem
  store d l q := (l.getLast?.getD (d (0,0,0,false)),B.store d l.dropLast q)
  tick d m dir s c :=
    let v := B.tick d m dir s.2 c
    ((s.1,v.1),v.2)
  close d out m s :=
    let v := B.tick d m true s.2 (revCol s.1)
    let z := B.close d out m v.1
    (z.1,z.2 ++ [revCol v.2])
  single := by
    intro d m dir l q c
    dsimp only
    rw [B.single]
  lower := by
    intro T d out m q l hl
    induction l using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton l c _ =>
      have h : l.length = B.len := by simpa using hl
      simp only [List.getLast?_concat,List.dropLast_concat,Option.getD_some]
      rw [B.single,B.lower d out m _ _ h]
      simp [finish,Sweep.flip,walk]

abbrev IOState := Buffer (span K B.len) ⊕ (Bool × Buffer (span K B.len))
abbrev Inner := IOState B ⊕ ((Slot K B.len × Option (Core K)) ⊕
  (Mode × PC B.Mem (bits K)))
abbrev Place (S : Type) := Inner B ⊕ S

def emit (out : S) : Bits → Place B S
  | [] => .inr out
  | x::xs => if h : xs.length ≤ span K B.len then .inl (.inl (.inr (x,⟨xs,h⟩))) else .inr out

/-- 门控读带时保留完整帧。进入扫描才按当前阶段压缩。 -/
def route (d : Codec K) (c : Slot K B.len) : Addr K S → Place B S
  | .inr out => emit B out (layout c.val).reverse
  | .inl (.inl p) => .inl (.inr (.inl (c,p)))
  | .inl (.inr (m,.enter false q)) =>
    let y := walk (LucasBridge.engine d m false) q c.val
    .inl (.inr (.inr (m,.enter false (B.store d y.2 y.1))))
  | .inl (.inr (m,_)) => .inl (.inr (.inr (m,.enter false (B.store d [] (LucasPair.initial K,(none,none))))))

def link (d : Codec K) (out : S) (m : Mode) : PC B.Mem (bits K) → Place B S
  | .done q =>
    let z := B.close d out m q
    route B d (keep B.len z.2) z.1
  | s => .inl (.inr (.inr (m,s)))

def load (d : Codec K) (S : Type) (l : Bits) : Place B S :=
  if h : l.length < span K B.len then .inl (.inl (.inl ⟨l,h.le⟩))
  else route B d (keep B.len (unpack (bits K) B.len l)) (start K S)

def program (d : Codec K) (out : S)
    (next : S → Cmd (Place B S)) : Place B S → Cmd (Place B S)
  | .inl (.inl (.inl l)) => .getA (fun o => load B d S (l.val ++ [o.getD false]))
  | .inl (.inl (.inr (x,r))) => .putA x (emit B out r.val)
  | .inl (.inr (.inl (c,p))) => .getB (fun o => route B d c (branch out p o))
  | .inl (.inr (.inr (m,s))) => command (B.tick d m) (link B d out m) s
  | .inr s => next s

variable {d : Codec K} {out : S} {P : Place B S → Cmd (Place B S)}

structure Wired (P : Place B S → Cmd (Place B S)) (d : Codec K) (out : S) : Prop where
  loadA : ∀ l, P (.inl (.inl (.inl l))) = .getA (fun o => load B d S (l.val ++ [o.getD false]))
  saveA : ∀ x r, P (.inl (.inl (.inr (x,r)))) = .putA x (emit B out r.val)
  gateB : ∀ c p, P (.inl (.inr (.inl (c,p)))) = .getB (fun o => route B d c (branch out p o))
  inside : ∀ m, Connected P (B.tick d m) (link B d out m)

theorem wired (d : Codec K) (out : S) (next : S → Cmd (Place B S)) :
    Wired B (program B d out next) d out := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro m s hs
  cases s with
  | done q => exact (hs q rfl).elim
  | _ => rfl

private theorem feed (h : Wired B P d out) (l r : Bits) (hl : (l++r).length = span K B.len)
    (hr : Runs P (load B d S (l++r)) u a b tree) :
    Runs P (load B d S l) u (r++a) b (timed r.length tree) := by
  induction r generalizing l with
  | nil => simpa [timed] using hr
  | cons c r ih =>
    have hm : l.length < span K B.len := by simp at hl; omega
    rw [load,dite_eq_left hm,List.length_cons,timed_succ]
    apply Runs.getA (h.loadA _)
    exact ih (l++[c]) (by simpa using hl) (by simpa using hr)

private theorem drain (h : Wired B P d out) (r : Bits) (hr : r.length ≤ span K B.len)
    (rest : Runs P (.inr out) u (r.reverse++a) b tree) :
    Runs P (emit B out r) u a b (timed r.length tree) := by
  induction r generalizing a with
  | nil => simpa [emit,timed] using rest
  | cons c r ih =>
    have hm : r.length ≤ span K B.len := by simp at hr; omega
    rw [emit,dite_eq_left hm,List.length_cons,timed_succ]
    apply Runs.putA (h.saveA _ _)
    apply ih hm
    simpa using rest

def holds (P : Place B S → Cmd (Place B S)) (d : Codec K) (u a : Bits)
    (s : Addr K S) (l : List (Col K)) (b : Bits) (t : Tree) :=
  Runs P (route B d (keep B.len l) s) u (stack (l.drop B.len) a) b t

private theorem step (h : Wired B P d out) (m : Mode) (q : LucasPair.State K × Look K)
    (l r : List (Col K)) (hl : l.length = B.len)
    (rest : let w := both (LucasBridge.engine d m) q (l++r)
            holds B P d u a (LucasBridge.wire out m (.done w.1)) w.2 b tree) :
    holds B P d u a (.inl (.inr (m,.enter false q))) (l++r) b
      (timed (cost (bits K) r.length) tree) := by
  let g := LucasBridge.engine d m
  let x := walk (g false) q l
  let y := both g x.1 r
  let z := walk (g true) y.1 (Sweep.flip x.2)
  have hx : x.2.length = B.len := (length_walk _ _ _).trans hl
  have hz : (Sweep.flip z.2).length = B.len := by
    rw [flip_length]
    exact (length_walk _ _ _).trans ((flip_length _).trans hx)
  have cut (p v : List (Col K)) (hp : p.length = B.len) :
      (keep B.len (p++v)).val = p ∧ (p++v).drop B.len = v := by
    simp only [keep,← hp,List.take_left,List.drop_left,and_self]
  have hk : keep B.len (Sweep.flip z.2 ++ y.2) = keep B.len (Sweep.flip z.2) := by
    apply Subtype.ext
    rw [(cut _ _ hz).1]
    exact (List.take_of_length_le hz.le).symm
  rw [LucasCache.split] at rest
  change holds B P d u a (LucasBridge.wire out m (.done z.1)) (Sweep.flip z.2 ++ y.2) b tree at rest
  rw [holds,hk,(cut _ _ hz).2] at rest
  rw [holds,route,(cut l r hl).1,(cut l r hl).2]
  apply both_runs (h.inside m) r (q := B.store d x.2 x.1)
  rw [B.upper,link,B.lower d out m _ _ hx]
  exact rest

def executor (h : Wired B P d out) (u a : Bits) (N : ℕ) (hh : B.len ≤ N) : Executor d out N (N-B.len) where
  holds := holds B P d u a
  read p l b t hr := Runs.getB (h.gateB _ p) hr
  round m s l b t hl hr := by
    have hp : (l.take B.len).length = B.len := by simp [hl,hh]
    have eq : (l.drop B.len).length = N-B.len := by simp [hl]
    rw [← List.take_append_drop B.len l,← eq]
    apply step B h m (s,(none,none)) (l.take B.len) (l.drop B.len) hp
    rw [List.take_append_drop,LucasBridge.engine,LucasWatch.attached]
    exact hr

/-- 真实双栈入口。装载和恢复各计一次，跨平方时低位不落栈。 -/
theorem batch {x n v extra : ℕ} (h : Wired B P d out)
    (hh : B.len ≤ N) (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^(extra+1)) [MOD n] →
      Runs P (.inr out) u (stack (ready d N z n) a) b tree) :
    Runs P (load B d S []) u (stack (ready d N x n) a) (tape extra b)
      (timed (LucasCache.total K B.len N (extra+1)) tree) := by
  have post (z : ℕ) (hz : z < 2*n) (he : z ≡ (2^K)^N*v^(2^(extra+1)) [MOD n]) :
      holds B P d u a (.inr out) (ready d N z n) b (timed (span K B.len) tree) := by
    obtain ⟨hs,hf⟩ := LucasCache.frame (a := a) (ready d N z n) (H := B.len) (by rwa [LucasCache.size])
    rw [holds,route,← hs,← List.length_reverse]
    apply drain B h _ (by rw [List.length_reverse,hs])
    rw [List.reverse_reverse,← hf]
    exact r z hz he
  have run := execute (executor B h u a N hh) hN ho hR hx hv post
  obtain ⟨hs,hf⟩ := LucasCache.frame (a := a) (ready d N x n) (H := B.len) (by rwa [LucasCache.size])
  rw [LucasCache.total,hf,timed_add,timed_add]
  conv => rhs; arg 1; rw [← hs]
  apply feed B h [] _ (by simpa using hs)
  rw [List.nil_append,load,dite_eq_right (by omega),LucasCache.decode _ (keep B.len _).property]
  have hk (l : List (Col K)) : keep B.len (keep B.len l).val = keep B.len l :=
    Subtype.ext (List.take_of_length_le (keep B.len l).property)
  rw [hk]
  exact run

end Device

abbrev IOState (K : ℕ) := Buffer (span K 2) ⊕ (Bool × Buffer (span K 2))
abbrev Inner (K : ℕ) := IOState K ⊕ ((Slot K 2 × Option (Core K)) ⊕
  (Mode × PC (Stored K) (bits K)))
abbrev Place (K : ℕ) (S : Type) := Inner K ⊕ S

abbrev load (d : Codec K) := Device.load (two K) d
abbrev program (d : Codec K) := Device.program (S := S) (two K) d
abbrev Wired (P : Place K S → Cmd (Place K S)) := Device.Wired (two K) P

theorem wired (d : Codec K) (out : S) (next : S → Cmd (Place K S)) :
    Wired (program d out next) d out := Device.wired (two K) d out next

variable {d : Codec K} {out : S} {P : Place K S → Cmd (Place K S)}

theorem batch {x n v extra : ℕ} (h : Wired P d out)
    (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n)
    (hv : x ≡ (2^K)^N*v [MOD n])
    (r : ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^(extra+1)) [MOD n] →
      Runs P (.inr out) u (stack (ready d N z n) a) b tree) :
    Runs P (load d S []) u (stack (ready d N x n) a) (tape extra b)
      (timed (LucasCache.total K 2 N (extra+1)) tree) := by
  exact Device.batch (two K) h hN hN ho hR hx hv r

theorem gain (K N L : ℕ) (hn : 1 < N) (hl : 0 < L) :
    LucasCache.total K 1 N L =
      LucasCache.total K 2 N L + (4*trips (L*N)-2)*(3*K+2) := by
  have h₁ := LucasCache.saved K 1 N L (by omega) hn hl
  have h₂ := LucasCache.saved K 2 N L hn hn hl
  unfold span bits at h₁ h₂
  linarith only [h₁,h₂]

theorem limits (L : ℕ) :
    (LucasCache.total 16384 2 9 L ≤ 131072^2/2 ↔ L ≤ 1386) ∧
    (LucasCache.total 16384 2 9 L ≤ 11*131072^2/20 ↔ L ≤ 1525) ∧
    (166318246 + LucasCache.total 16384 2 9 L + 9 ≤ 11453802336 + 49153 ↔ L ≤ 1822) ∧
    (902*LucasSweep.bill 16384 9 ≤ LucasCache.total 16384 2 9 L ↔ 2320 ≤ L) := by
  rw [LucasCache.total_eq]
  norm_num [LucasSweep.bill,cost,bits]
  omega

end BitRace.EF.Criterion.LucasThin
