import LucasDriver

/-! 双列驻留的逐平方检测。跨界命中时保留已执行下一轮首步的帧，
    输出显式携带该标志。读控制位的时点沿用跨界调度。 -/

namespace BitRace.EF.Criterion.LucasStop

open BitRace.Replay Sweep MulDigit LucasSweep LucasPair LucasBridge
open LucasCache (span keep unpack Slot)
open LucasWatch (Small Verdict watch flags used done)

variable {K N n x i : ℕ} {S : Type} {a b u : Bits} {tree : Tree}

def measure (d : Codec K) (l : List (Col K)) : Verdict :=
  LucasWatch.hit (LucasWatch.expand (l.foldr (watch d) .empty))

private theorem same (e : Full K) (d : Codec K) (N x y n z m : ℕ) :
    ((rows e N x y n z m).map (pack e d false)).foldr (watch d) .empty =
      (ready d N y n).foldr (watch d) .empty := by
  induction N generalizing x y n z m with
  | zero => rfl
  | succ N ih =>
    simp only [rows,ready,List.map_cons,List.foldr_cons,ih]
    simp [watch,pack,lane]

theorem measure_input {v : ℕ} (e : Full K) (d : Codec K) (hk : 5 ≤ K)
    (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n]) (i : ℕ) :
    measure d (LucasSweep.input e d N x n i) = flags n v := by
  have h : measure d (ready d N x n) = flags n v := by
    funext neg
    apply Bool.eq_iff_iff.mpr
    rw [measure,LucasWatch.watch_correct d hk hR hu hx,LucasWatch.decode ho hv]
    cases neg <;> simp [flags]
  unfold measure LucasSweep.input
  split
  · exact h
  · unfold Mont.frame
    rw [same]
    exact h

abbrev Exit (S : Type) := (Bool × Bool) → Verdict → S

/-- 提前命中且已完成的块数为奇数时，帧内多做了下一次平方的首步。 -/
def lag (t j N i : ℕ) := if j ≤ t then (j*N-i)%2 else 0

def charge (K H N j : ℕ) := span K H + (trips (j*N)*cost (bits K) (N-H)+j)

namespace Controller

variable (B : LucasPhase.Kernel K)

abbrev IOState := Buffer (span K B.len) ⊕ ((Bool × Bool) × Verdict × Bool × Buffer (span K B.len))
abbrev Inner := IOState B ⊕ ((Slot K B.len × (Digit K ⊕ Verdict)) ⊕
  (Mode × PC (B.Payload) (bits K)))
abbrev Place (S : Type) := Inner B ⊕ S

def engine (d : Codec K) (m : Mode) := B.run d m

def emit (out : Exit S) (dirty : Bool × Bool) (f : Verdict) : Bits → Place B S
  | [] => .inr (out dirty f)
  | x::xs => if h : xs.length ≤ span K B.len then .inl (.inl (.inr (dirty,f,x,⟨xs,h⟩)))
             else .inr (out dirty f)

def leave (out : Exit S) (c : Slot K B.len) (dirty : Bool × Bool) (f : Verdict) : Place B S :=
  emit B out dirty f (layout c.val).reverse

def route (d : Codec K) (S : Type) (c : Slot K B.len) : Addr K Unit → Place B S
  | .inl (.inl (some p)) => .inl (.inr (.inl (c,.inl p.part)))
  | .inl (.inr (m,.enter false q)) =>
    let y := walk (LucasBridge.engine d m false) q c.val
    .inl (.inr (.inr (m,.enter false (B.beginAt d m y.2 y.1))))
  | _ => .inl (.inl (.inl ⟨[],by simp⟩))

abbrev Port (S : Type) := Slot K B.len → Exit (Place B S)

def choose (d : Codec K) (send : Port B S) (c : Slot K B.len) :
    Digit K ⊕ Verdict → Option Bool → Place B S
  | .inl p,o => route B d S c (branch () (some (boot false p)) o)
  | .inr f,o => if done f || !(o.getD false) then send c (false,o.getD false) f
                else route B d S c (start K Unit)

def dispatch (d : Codec K) (send : Port B S) (m : Mode) (c : Slot K B.len)
    (q : Addr K Unit) (f : Verdict) : Place B S :=
  match m with
  | .last => send c (false,false) f
  | .cross => if done f then send c (true,true) f else route B d S c q
  | .pair => match q with
    | .inl (.inl none) => .inl (.inr (.inl (c,.inr f)))
    | _ => route B d S c q

def link (d : Codec K) (send : Port B S) (m : Mode) : PC (B.Payload) (bits K) → Place B S
  | .done p =>
    let (z,w) := B.unload d m p
    dispatch B d send m (keep B.len z.2) z.1 (LucasWatch.hit (LucasWatch.expand (z.2.foldr (watch d) w)))
  | s => .inl (.inr (.inr (m,s)))

def load (d : Codec K) (S : Type) (l : Bits) : Place B S :=
  if h : l.length < span K B.len then .inl (.inl (.inl ⟨l,h.le⟩))
  else route B d S (keep B.len (unpack (bits K) B.len l)) (start K Unit)

def program (d : Codec K) (out : Exit S)
    (next : S → Cmd (Place B S)) (send : Port B S := leave B out) : Place B S → Cmd (Place B S)
  | .inl (.inl (.inl l)) => .getA (fun o => load B d S (l.val ++ [o.getD false]))
  | .inl (.inl (.inr (j,f,x,r))) => .putA x (emit B out j f r.val)
  | .inl (.inr (.inl (c,p))) => .getB (choose B d send c p)
  | .inl (.inr (.inr (m,s))) => command (engine B d m) (link B d send m) s
  | .inr s => next s

variable {send : Port B S} {d : Codec K} {out : Exit S} {P : Place B S → Cmd (Place B S)}

structure Wired (P : Place B S → Cmd (Place B S)) (d : Codec K) (out : Exit S)
    (send : Port B S := leave B out) : Prop where
  loadA : ∀ l, P (.inl (.inl (.inl l))) = .getA (fun o => load B d S (l.val ++ [o.getD false]))
  saveA : ∀ j f x r, P (.inl (.inl (.inr (j,f,x,r)))) = .putA x (emit B out j f r.val)
  gateB : ∀ c p, P (.inl (.inr (.inl (c,p)))) = .getB (choose B d send c p)
  inside : ∀ m, Connected P (engine B d m) (link B d send m)

theorem wired (d : Codec K) (out : Exit S) (next : S → Cmd (Place B S))
    (send : Port B S := leave B out) :
    Wired B (program B d out next send) d out send := by
  refine ⟨fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,?_⟩
  intro m s hs
  cases s with
  | done q => exact (hs q rfl).elim
  | _ => rfl

private theorem feed (h : Wired B P d out send) (l r : Bits) (hl : (l++r).length = span K B.len)
    (hr : Runs P (load B d S (l++r)) u a b tree) :
    Runs P (load B d S l) u (r++a) b (timed r.length tree) := by
  induction r generalizing l with
  | nil => simpa [timed] using hr
  | cons c r ih =>
    have hm : l.length < span K B.len := by simp at hl; omega
    rw [load,dite_eq_left hm,List.length_cons,timed_succ]
    apply Runs.getA (h.loadA _)
    exact ih (l++[c]) (by simpa using hl) (by simpa using hr)

theorem drain (h : Wired B P d out send) (j : Bool × Bool) (f : Verdict) (r : Bits) (hr : r.length ≤ span K B.len)
    (rest : Runs P (.inr (out j f)) u (r.reverse++a) b tree) :
    Runs P (emit B out j f r) u a b (timed r.length tree) := by
  induction r generalizing a with
  | nil => simpa [emit,timed] using rest
  | cons c r ih =>
    have hm : r.length ≤ span K B.len := by simp at hr; omega
    rw [emit,dite_eq_left hm,List.length_cons,timed_succ]
    apply Runs.putA (h.saveA _ _ _ _)
    apply ih hm
    simpa using rest


def holds (P : Place B S → Cmd (Place B S)) (u a : Bits)
    (s : Slot K B.len → Place B S) (l : List (Col K)) (b : Bits) (t : Tree) :=
  Runs P (s (keep B.len l)) u (stack (l.drop B.len) a) b t

def post (d : Codec K) (send : Port B S) (m : Mode) (q : Addr K Unit)
    (l : List (Col K)) (c : Slot K B.len) :=
  dispatch B d send m c q (measure d l)

private theorem step (h : Wired B P d out send) (m : Mode) (q : LucasPair.State K × Look K)
    (l r : List (Col K)) (hl : l.length = B.len) (sim : B.Matches d m q l r)
    (rest : let w := both (LucasBridge.engine d m) q (l++r)
            holds B P u a (post B d send m (LucasBridge.wire () m (.done w.1)) w.2) w.2 b tree) :
    holds B P u a (fun c => route B d S c (.inl (.inr (m,.enter false q)))) (l++r) b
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
  change holds B P u a (post B d send m (LucasBridge.wire () m (.done z.1)) (Sweep.flip z.2 ++ y.2)) (Sweep.flip z.2 ++ y.2) b tree at rest
  rw [holds,hk,(cut _ _ hz).2] at rest
  rw [holds,route,(cut l r hl).1,(cut l r hl).2]
  apply both_runs (h.inside m) r (q := B.beginAt d m x.2 x.1)
  unfold LucasPhase.Kernel.Matches at sim
  have hp := congrArg Prod.fst sim
  have ho := congrArg Prod.snd sim
  dsimp only at hp ho
  rw [engine,link,hp,ho]
  dsimp only [LucasThin.finish]
  unfold post measure at rest
  rw [List.foldr_append] at rest
  exact rest


private theorem round (h : Wired B P d out send) (m : Mode) (s : LucasPair.State K)
    (l : List (Col K)) (hl : l.length = N)
    (hh : B.len ≤ N)
    (sim : B.Matches d m (s,none,none) (l.take B.len) (l.drop B.len))
    (rest : let w := resultWith (decide (m = .cross)) d s l
            holds B P u a (post B d send m (after () m w.1 (look d w.2)) w.2) w.2 b tree) :
    holds B P u a (fun c => route B d S c (scan m s)) l b
      (timed (cost (bits K) (N-B.len)) tree) := by
  have hp : (l.take B.len).length = B.len := by simp [hl]; omega
  have eq : (l.drop B.len).length = N-B.len := by simp [hl]
  rw [← List.take_append_drop B.len l,← eq]
  apply step B h m (s,(none,none)) (l.take B.len) (l.drop B.len) hp sim
  rw [List.take_append_drop,LucasBridge.engine,LucasWatch.attached]
  exact rest

private theorem launch_pair (d : Codec K) (send : Port B S) (q : LucasPair.State K)
    (l : List (Col K)) :
    post B d send .pair (launch q) l = fun c => route B d S c (launch q) := by
  cases q <;> rfl

private def restAt (d : Codec K) (send : Port B S) (e : Full K) (N n z k : ℕ)
    (c : Slot K B.len) :=
  let f := measure d (LucasSweep.input e d N z n k)
  if done f then send c (decide (k = 1),true) f
  else route B d S c (launch (sched K N z k))

private theorem block (h : Wired B P d out send) (e : Full K) (cov : B.Covers e d N) (hh : B.len ≤ N) (hN : 1 < N) (ho : Odd n)
    (hR : 4*n ≤ (2^K)^N) (hx : x < 2*n) (t j : ℕ) (hz : t = 0 → j = 0)
    (more : let z := Mont.running K n x x N
            match t with
            | 0 => holds B P u a (fun c => send c (false,false) (measure d (ready d N z n)))
                (ready d N z n) b tree
            | t'+1 => ∀ k : ℕ, k = (N-i)%2 →
                holds B P u a (restAt B d send e N n z k) (LucasSweep.input e d N z n k)
                  (tape t' b) (timed (trips (j*N-k)*cost (bits K) (N-B.len)+j) tree))
    (hi : i < N) :
    holds B P u a (fun c => route B d S c (launch (sched K N x i)))
      (LucasSweep.input e d N x n i) (tape t b) (timed (feeAt K (N-B.len) N j i) tree) := by
  have hn : 0 < n := by omega
  have sx : x < (2^K)^N := by omega
  have sn : n < (2^K)^N := by omega
  let D := cost (bits K) (N-B.len)
  induction hj : N-i using Nat.strong_induction_on generalizing i with
  | ind w ih =>
    obtain ⟨hl,hs⟩ := groupStep e d hn hR hx hi
    unfold result at hs
    by_cases hlast : i+1=N
    · have seed : boot false (LucasSweep.init K x i).part = LucasSweep.init K x i := by
        simp [LucasSweep.init,show i ≠ 0 by omega,boot]
      simp only [tailGate hN hlast]
      cases t with
      | zero =>
        rw [hz rfl,show feeAt K (N-B.len) N 0 i = D + 1 by
          unfold feeAt trips
          rw [show N-i=1 by omega,zero_mul,zero_add]
          simp [D],timed_succ]
        apply Runs.getB (h.gateB _ (.inl (LucasSweep.init K x i).part))
        simp only [choose,seed]
        apply round B h .last (.plain (LucasSweep.init K x i)) _ hl hh (cov .last x n i sx sn hi)
        obtain ⟨_,hw⟩ := trajectoryStep e d hn hR hx hi
        rw [ite_eq_left hlast] at hw
        let l := (result d (.plain (LucasSweep.init K x i)) (LucasSweep.input e d N x n i)).2
        change holds B P u a (fun c => send c (false,false) (measure d l)) l b tree
        unfold l
        rw [plain,hw.2]
        exact more
      | succ t =>
        rw [show feeAt K (N-B.len) N j i = D + (trips (j*N-1)*D+j)+1 by
          unfold feeAt
          rw [show trips (j*N+(N-i)) = 1+trips (j*N-1) by unfold trips; omega]
          unfold D; ring,timed_succ]
        apply Runs.getB (h.gateB _ (.inl (LucasSweep.init K x i).part))
        simp only [choose,seed]
        rw [timed_add]
        apply round B h .cross (.start (LucasSweep.init K x i) (some (boot true 0))) _ hl hh (cov .cross x n i sx sn hi)
        obtain ⟨hm,hr,hw⟩ := bridgeStep e d hN ho hR hx hlast
        dsimp only
        rw [show decide (Mode.cross = Mode.cross) = true by rfl,LucasBridge.after,
          ite_eq_right (by decide : Mode.cross ≠ Mode.last),hm,
          ite_eq_right (by decide : ¬false=true),hr,hw]
        exact more 1 (by omega)
    · have hnxt : i+1<N := by omega
      simp only [normal hnxt]
      by_cases htwo : i+2 < N
      · rw [ite_eq_left htwo] at hs
        rw [show feeAt K (N-B.len) N j i = D + feeAt K (N-B.len) N j (i+2) by
          unfold feeAt
          rw [show trips (j*N+(N-i)) = 1 + trips (j*N+(N-(i+2))) by unfold trips; omega]
          unfold D; ring,timed_add]
        apply round B h .pair (sched K N x i) _ hl hh (cov .pair x n i sx sn hi)
        dsimp only
        rw [show decide (Mode.pair = Mode.cross) = false by rfl,LucasBridge.after,
          ite_eq_right (by decide : Mode.pair ≠ Mode.last),hs.1,
          ite_eq_right (by decide : ¬false=true),hs.2.1,hs.2.2,launch_pair]
        apply ih (N-(i+2)) (by omega) (i := i+2) _ htwo rfl
        simpa only [show (N-(i+2))%2 = (N-i)%2 by omega] using more
      · rw [ite_eq_right htwo] at hs
        rw [show feeAt K (N-B.len) N j i = D + (trips (j*N-0)*D+j+1) by
          unfold feeAt
          rw [show trips (j*N+(N-i)) = 1 + trips (j*N-0) by unfold trips; omega]
          unfold D; ring,timed_add]
        apply round B h .pair (sched K N x i) _ hl hh (cov .pair x n i sx sn hi)
        dsimp only
        rw [show decide (Mode.pair = Mode.cross) = false by rfl,LucasBridge.after,
          ite_eq_right (by decide : Mode.pair ≠ Mode.last),hs.1,ite_eq_left rfl,hs.2,timed_succ]
        apply Runs.getB (h.gateB _ (.inr (measure d (ready d N (Mont.running K n x x N) n))))
        cases t with
        | zero =>
          simp only [hz rfl,Nat.zero_mul,Nat.sub_zero,show trips 0 = 0 by rfl,Nat.add_zero,timed]
          simp only [choose,tape,List.replicate_zero,List.nil_append,List.head?_cons,
            Option.getD_some,Bool.not_false,Bool.or_true,ite_true,List.tail_cons]
          exact more
        | succ t =>
          simp only [choose,tape,List.replicate_succ,List.cons_append,List.head?_cons,
            Option.getD_some,Bool.not_true,Bool.or_false,List.tail_cons]
          exact more 0 (by omega)


private theorem chain {v t : ℕ} (h : Wired B P d out send) (e : Full K) (cov : B.Covers e d N) (hk : 5 ≤ K)
    (hh : B.len ≤ N) (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : let j := used n v t
         let k := lag t j N i
         ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^j) [MOD n] →
         holds B P u a (fun c => send c (decide (k = 1),decide (j ≤ t)) (flags n (v^(2^j))))
           (LucasSweep.input e d N z n k) ((tape t b).drop j) tree) (hi : i < N) :
    holds B P u a (fun c => route B d S c (launch (sched K N x i)))
      (LucasSweep.input e d N x n i) (tape t b)
      (timed (feeAt K (N-B.len) N (used n v t-1) i) tree) := by
  induction t generalizing x v i with
  | zero =>
    apply block B h e cov hh hN ho hR hx 0 _ (fun _ => rfl) _ hi
    obtain ⟨hl,hc⟩ := Mont.redc ho hR hx hx
    have hs := LucasWatch.liftSquare ho hv hc
    have hf := measure_input e d hk ho hR hu hl hs 0
    simp only [LucasSweep.input,ite_true] at hf
    dsimp only
    simp only [hf]
    simpa [used,lag,tape,LucasSweep.input] using r _ hl (by simpa [used] using hs)
  | succ t ih =>
    apply block B h e cov hh hN ho hR hx (t+1) _ (by omega) _ hi
    obtain ⟨hl,hc⟩ := Mont.redc ho hR hx hx
    have hs := LucasWatch.liftSquare ho hv hc
    intro z k hk'
    have hf := measure_input e d hk ho hR hu hl hs k
    unfold restAt
    dsimp only [z]
    rw [used] at r ⊢
    by_cases hit : done (flags n (v^2)) = true
    · rw [ite_eq_left hit] at r ⊢
      simp only [hf,hit,ite_true,show 1-1=0 by rfl,Nat.zero_mul,Nat.zero_sub,
        show trips 0 = 0 by rfl,Nat.add_zero,timed]
      simpa [lag,tape,List.replicate_succ,hk'] using r _ hl (by simpa using hs)
    · rw [ite_eq_right hit] at r ⊢
      have hj := (LucasWatch.used_le n (v^2) t).1
      have he : feeAt K (N-B.len) N (used n (v^2) t-1) k =
          trips (used n (v^2) t*N-k)*cost (bits K) (N-B.len)+used n (v^2) t := by
        unfold feeAt
        rw [Nat.sub_mul,one_mul,show used n (v^2) t*N-N+(N-k)=used n (v^2) t*N-k by
          have := Nat.mul_le_mul_right N hj; rw [one_mul] at this; omega]
        omega
      simp only [hf,hit,Nat.add_sub_cancel_left]
      rw [← he]
      apply ih hl hs _ (by omega)
      dsimp only
      intro y hy hy'
      have ha : lag (t+1) (1+used n (v^2) t) N i = lag t (used n (v^2) t) N k := by
        have := Nat.mul_le_mul_right N hj
        unfold lag
        rw [add_mul,one_mul]
        rw [one_mul] at this
        split_ifs <;> omega
      have hpow : v^(2^(1+used n (v^2) t)) = (v^2)^(2^used n (v^2) t) := by
        rw [pow_add,pow_one,pow_mul]
      dsimp only at r
      rw [ha,hpow] at r
      simp only [show (1+used n (v^2) t ≤ t+1) = (used n (v^2) t ≤ t) by simp [add_comm 1]] at r
      simpa [tape,List.replicate_succ,add_comm 1] using r y hy hy'


/-- 在写回低位之前交接给后继，时钟只含装载和实际执行的往返与读带。 -/
theorem residentOn {v extra : ℕ} (h : Wired B P d out send) (e : Full K) (cov : B.Covers e d N) (hk : 5 ≤ K)
    (hh : B.len ≤ N) (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : let j := used n v extra
         let k := lag extra j N 0
         ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^j) [MOD n] →
         holds B P u a (fun c => send c (decide (k = 1),decide (j ≤ extra)) (flags n (v^(2^j))))
           (LucasSweep.input e d N z n k) ((tape extra b).drop j) tree) :
    Runs P (load B d S []) u (stack (ready d N x n) a) (tape extra b)
      (timed (charge K B.len N (used n v extra)) tree) := by
  have run := chain B (t := extra) h e cov hk hh hN ho hR hu hx hv r (show 0 < N by omega)
  have hf' : feeAt K (N-B.len) N (used n v extra-1) 0 =
      trips (used n v extra*N)*cost (bits K) (N-B.len)+used n v extra := by
    have hj := (LucasWatch.used_le n v extra).1
    unfold feeAt
    rw [Nat.sub_zero]
    rw [show (used n v extra-1)*N+N=used n v extra*N by
      conv => lhs; rhs; rw [← one_mul N]
      rw [← add_mul,Nat.sub_add_cancel hj],Nat.sub_add_cancel hj]
  rw [hf'] at run
  obtain ⟨hs,hf⟩ := LucasCache.frame (a := a) (ready d N x n) (H := B.len) (by rwa [LucasCache.size])
  rw [charge,hf,timed_add]
  conv => rhs; arg 1; rw [← hs]
  apply feed B h [] _ (by simpa using hs)
  rw [List.nil_append,load,dite_eq_right (by omega),LucasCache.decode _ (keep B.len _).property]
  have hk (l : List (Col K)) : keep B.len (keep B.len l).val = keep B.len l :=
    Subtype.ext (List.take_of_length_le (keep B.len l).property)
  rw [hk]
  exact run

/-- 原全域驱动器的兼容入口。 -/
theorem resident (B : LucasPhase.Driver K) {v extra : ℕ}
    {send : Port B.kernel S} {d : Codec K} {out : Exit S} {P : Place B.kernel S → Cmd (Place B.kernel S)} (h : Wired B P d out send) (e : Full K) (hk : 5 ≤ K)
    (hh : B.len ≤ N) (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : let j := used n v extra
         let k := lag extra j N 0
         ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^j) [MOD n] →
         holds B P u a (fun c => send c (decide (k = 1),decide (j ≤ extra)) (flags n (v^(2^j))))
           (LucasSweep.input e d N z n k) ((tape extra b).drop j) tree) :
    Runs P (load B d S []) u (stack (ready d N x n) a) (tape extra b)
      (timed (charge K B.len N (used n v extra)) tree) :=
  residentOn B.kernel h e (B.covers e d hh) hk hh hN ho hR hu hx hv r

end Controller

abbrev Place (K : ℕ) := Controller.Place (LucasPhase.two K).driver.kernel
abbrev load (d : Codec K) := Controller.load (LucasPhase.two K).driver.kernel d
abbrev program (d : Codec K) := Controller.program (S := S) (LucasPhase.two K).driver.kernel d
abbrev Wired (P : Place K S → Cmd (Place K S)) := Controller.Wired (LucasPhase.two K).driver.kernel P
abbrev front (K : ℕ) := charge K 2

theorem wired (d : Codec K) (out : Exit S) (next : S → Cmd (Place K S)) :
    Wired (program d out next) d out := Controller.wired (LucasPhase.two K).driver.kernel d out next _

variable {d : Codec K} {out : Exit S} {P : Place K S → Cmd (Place K S)}

/-- 逐次检测的跨界入口。第一个布尔量标记工作轨是否含下一平方的首步。
    第二个布尔量标记是否有未读控制位。保留这些位，允许任意输入、两栈任意底部和后继。 -/
theorem untilSign {v extra : ℕ} (h : Wired P d out) (e : Full K) (hk : 5 ≤ K)
    (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : let j := used n v extra
         let k := lag extra j N 0
         ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^j) [MOD n] →
         Runs P (.inr (out (decide (k = 1),decide (j ≤ extra)) (flags n (v^(2^j))))) u
           (stack (LucasSweep.input e d N z n k) a) ((tape extra b).drop j) tree) :
    Runs P (load d S []) u (stack (ready d N x n) a) (tape extra b)
      (timed (LucasCache.total K 2 N (used n v extra)) tree) := by
  let j := used n v extra
  let k := lag extra j N 0
  have postRun (z : ℕ) (hz : z < 2*n) (he : z ≡ (2^K)^N*v^(2^j) [MOD n]) :
      Controller.holds (LucasPhase.two K).driver.kernel P u a (fun c => Controller.leave (LucasPhase.two K).driver.kernel out c (decide (k = 1),decide (j ≤ extra)) (flags n (v^(2^j))))
        (LucasSweep.input e d N z n k) ((tape extra b).drop j) (timed (span K 2) tree) := by
    have hk' : k < N := by unfold k lag; split <;> omega
    have hl := (trajectoryStep e d (by omega : 0 < n) hR hz hk').1
    obtain ⟨hs,hf⟩ := LucasCache.frame (a := a) (LucasSweep.input e d N z n k)
      (H := 2) (by omega)
    rw [Controller.holds,Controller.leave,← hs,← List.length_reverse]
    apply Controller.drain (LucasPhase.two K).driver.kernel h _ _ _ (by rw [List.length_reverse,hs])
    rw [List.reverse_reverse,← hf]
    exact r z hz he
  rw [show LucasCache.total K 2 N (used n v extra) =
    front K N (used n v extra) + span K 2 by unfold front charge LucasCache.total; omega,timed_add]
  exact Controller.resident (LucasPhase.two K).driver h e hk hN hN ho hR hu hx hv postRun

/-- 清除工作轨，保留根和模数。 -/
def erase (d : Codec K) (c : Col K) : Col K :=
  let (y,p,_,_) := d.symm c
  d (y,p,0,false)

theorem erase_input (e : Full K) (d : Codec K) (N x n i : ℕ) :
    (LucasSweep.input e d N x n i).map (erase d) = ready d N x n := by
  unfold LucasSweep.input
  split
  · induction N generalizing x n with
    | zero => rfl
    | succ N ih => simp [ready,erase,ih]
  · have h (x y n z m : ℕ) :
        ((rows e N x y n z m).map (pack e d false)).map (erase d) = ready d N y n := by
      induction N generalizing x y n z m with
      | zero => rfl
      | succ N ih =>
        simp only [rows,List.map_cons,ih,ready]
        simp [erase,pack,lane]
    exact h _ _ _ _ _

def scrub (d : Codec K) (dir : Bool) : Rule Unit (bits K) :=
  fun _ c => ((),if dir then c else erase d c)

theorem scrubbed (d : Codec K) (l : List (Col K)) :
    both (scrub d) () l = ((),l.map (erase d)) := by
  have f (l : List (Col K)) : walk (scrub d false) () l = ((),l.map (erase d)) := by
    induction l with
    | nil => rfl
    | cons c cs ih =>
      simp only [walk,show scrub d false () c = ((),erase d c) by rfl,ih,List.map_cons]
  have g (l : List (Col K)) : walk (scrub d true) () l = ((),l) := by
    induction l with
    | nil => rfl
    | cons c cs ih =>
      simp only [walk,show scrub d true () c = ((),c) by rfl,ih]
  simp only [both,f,g,Sweep.flip_flip]

abbrev Wash (K : ℕ) := PC Unit (bits K)

/-- 清带和清轨分别接线，二者独立收费。 -/
structure Cleanup (P : Place K S → Cmd (Place K S)) (d : Codec K) (out : Exit S)
    (w : Verdict → Wash K → Place K S) : Prop where
  pop : ∀ j f, P (.inr (out (j,true) f)) =
    .getB (fun o => .inr (out (j,o.getD false) f))
  run : ∀ f, Connected P (scrub d) (w f)
  enter : ∀ f, w f (.enter false ()) = .inr (out (true,false) f)
  leave : ∀ f, w f (.done ()) = .inr (out (false,false) f)

private theorem popped {w : Verdict → Wash K → Place K S} (g : Cleanup P d out w)
    (j : Bool) (f : Verdict) (m : ℕ) (r : Runs P (.inr (out (j,false) f)) u a b tree) :
    Runs P (.inr (out (j,true) f)) u a (tape m b) (timed (m+1) tree) := by
  induction m with
  | zero =>
    rw [timed_succ]
    exact .getB (g.pop j f) r
  | succ m ih =>
    rw [timed_succ]
    apply Runs.getB (g.pop j f)
    simpa [tape,List.replicate_succ] using ih

def cleanCost (K N extra j : ℕ) := LucasCache.total K 2 N j + (extra+1-j) +
  (if lag extra j N 0 = 1 then cost (bits K) N else 0)

/-- 完整恢复标准帧和两个栈底。只在跨界提前命中时加一趟全帧往返。 -/
theorem untilClean {v extra : ℕ} {w : Verdict → Wash K → Place K S}
    (h : Wired P d out) (g : Cleanup P d out w) (e : Full K) (hk : 5 ≤ K)
    (hN : 1 < N) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : let j := used n v extra
         ∀ z : ℕ, z < 2*n → z ≡ (2^K)^N*v^(2^j) [MOD n] →
         Runs P (.inr (out (false,false) (flags n (v^(2^j))))) u (stack (ready d N z n) a) b tree) :
    Runs P (load d S []) u (stack (ready d N x n) a) (tape extra b)
      (timed (cleanCost K N extra (used n v extra)) tree) := by
  rw [cleanCost,timed_add,timed_add]
  apply untilSign h e hk hN ho hR hu hx hv
  intro j k z hz he
  let f := flags n (v^(2^j))
  have hk' : k < N := by unfold k lag; split <;> omega
  have rest : Runs P (.inr (out (decide (k = 1),false) f)) u
      (stack (LucasSweep.input e d N z n k) a) b
      (timed (if k = 1 then cost (bits K) N else 0) tree) := by
    by_cases hit : k = 1
    · rw [ite_eq_left hit,decide_eq_true hit,← g.enter]
      have hl := (trajectoryStep e d (by omega : 0 < n) hR hz hk').1
      conv => rhs; rw [← hl]
      apply both_runs (g.run f)
      rw [scrubbed,g.leave,erase_input]
      exact r z hz he
    · have hzero : k = 0 := by unfold k lag at *; split_ifs at * <;> omega
      rw [ite_eq_right hit,decide_eq_false hit,hzero]
      exact r z hz he
  by_cases hj : j ≤ extra
  · rw [decide_eq_true hj,show extra+1-used n v extra=extra-j+1 by unfold j at *; omega]
    have ht : (tape extra b).drop j = tape (extra-j) b := by
      simp [tape,List.drop_append_of_le_length (by simpa using hj : j ≤ (List.replicate extra true).length)]
    rw [ht]
    exact popped g _ _ _ rest
  · have heq : j = extra+1 := by have hle := (LucasWatch.used_le n v extra).2; unfold j at *; omega
    rw [decide_eq_false hj,show extra+1-used n v extra=0 by unfold j at *; omega,
      show (tape extra b).drop j=b by simp [heq,tape,List.drop_append]]
    exact rest

abbrev Outer (K : ℕ) (S : Type) :=
  ((Bool × Verdict) ⊕ (Verdict × Wash K)) ⊕ S

def cleanExit (K : ℕ) (exit : Verdict → S) : Exit (Outer K S)
  | (j,true),f => .inl (.inl (j,f))
  | (true,false),f => .inl (.inr (f,.enter false ()))
  | (false,false),f => .inr (exit f)

def washWire (exit : Verdict → S) (f : Verdict) : Wash K → Place K (Outer K S)
  | .done _ => .inr (.inr (exit f))
  | q => .inr (.inl (.inr (f,q)))

def cleanProgram (d : Codec K) (exit : Verdict → S)
    (next : S → Cmd (Place K (Outer K S))) :=
  program d (cleanExit K exit) fun
    | .inl (.inl (j,f)) => .getB (fun o => .inr (cleanExit K exit (j,o.getD false) f))
    | .inl (.inr (f,q)) => command (scrub d) (washWire exit f) q
    | .inr s => next s

theorem cleanWired (d : Codec K) (exit : Verdict → S)
    (next : S → Cmd (Place K (Outer K S))) :
    Wired (cleanProgram d exit next) d (cleanExit K exit) ∧
    Cleanup (cleanProgram d exit next) d (cleanExit K exit) (washWire exit) := by
  refine ⟨wired _ _ _,fun j f => ?_,?_,fun _ => rfl,fun _ => rfl⟩
  · cases j <;> rfl
  · intro f s hs
    cases s with
    | done q => exact (hs q rfl).elim
    | _ => rfl


/-- 起点检测的出口。命中时不装载低列，也不弹出任何控制位。 -/
def initialExit (d : Codec K) (exit : Verdict → S) (f : Verdict) : Place K S :=
  if done f then .inr (exit f) else load d S []

theorem inspect {v : ℕ} {w : LucasWatch.CheckPC K → Place K S} {exit : Verdict → S}
    (h : Connected P (LucasWatch.attach (LucasWatch.identityRule K) (watch d)) w)
    (hw : ∀ s, w (.done ((),s)) = initialExit d exit (LucasWatch.hit (LucasWatch.expand s)))
    (hk : 5 ≤ K) (ho : Odd n) (hR : 4*n ≤ (2^K)^N) (hu : (2^K)^N ≤ 4*2^K*n)
    (hx : x < 2*n) (hv : x ≡ (2^K)^N*v [MOD n])
    (r : Runs P (initialExit d exit (flags n v)) u (stack (ready d N x n) a) b tree) :
    Runs P (w (.enter false ((),.empty))) u (stack (ready d N x n) a) b
      (timed (cost (bits K) N) tree) := by
  apply LucasWatch.inspectFrame h hw hk hR hu hx
  intro f hf
  have he : f = flags n v := by
    funext neg
    apply Bool.eq_iff_iff.mpr
    rw [hf,LucasWatch.decode ho hv]
    cases neg <;> simp [flags]
  rwa [he]

/-- 即使清空两栈，五列起提前退出也严格优于跑完整段。 -/
theorem early_gain {K N t j : ℕ} (hn : 5 ≤ N) (hj : j ≤ t) :
    cleanCost K N t j < LucasCache.total K 2 N (t+1) := by
  let D := cost (bits K) (N-2)
  have h1 : cost (bits K) N < 2*D := by
    unfold D cost bits
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 5+m-2=3+m by omega]
    nlinarith
  have h2 : trips (j*N)+2 ≤ trips ((t+1)*N) := by
    rw [add_mul,one_mul]
    have := Nat.mul_le_mul_right N hj
    unfold trips
    omega
  have h3 := Nat.mul_le_mul_right D h2
  rw [add_mul] at h3
  unfold cleanCost LucasCache.total
  unfold D at *
  split <;> omega

/-- 不含起点检测时，提前退出唯一的倒挂情形是三列、奇数次命中且只剩一次。 -/
theorem sharp {K N t j : ℕ} (hn : 2 ≤ N) (hj : j ≤ t) :
    if N = 3 ∧ j = t ∧ j%2 = 1 then
      cleanCost K N t j = LucasCache.total K 2 N (t+1) + 8*(3*K+2)
    else cleanCost K N t j < LucasCache.total K 2 N (t+1) := by
  by_cases h : 5 ≤ N
  · rw [ite_eq_right (by omega : ¬(N = 3 ∧ j = t ∧ j%2 = 1))]
    exact early_gain h hj
  have small : N = 2 ∨ N = 3 ∨ N = 4 := by omega
  rcases small with rfl|rfl|rfl
  · have ha : trips (j*2)+1 ≤ trips ((t+1)*2) := by unfold trips; omega
    have hb := Nat.mul_le_mul_right (cost (bits K) (2-2)) ha
    rw [add_mul,one_mul] at hb
    simp only [cleanCost,LucasCache.total,lag,ite_eq_left hj,Nat.sub_zero]
    have hc : cost (bits K) (2-2) = 4 := by simp [cost]
    split_ifs <;> omega
  · let D := cost (bits K) (3-2)
    have hd : D = 4*(3*K+2)+4 := by unfold D cost bits; ring
    have hf : cost (bits K) 3 = 12*(3*K+2)+4 := by unfold cost bits; ring
    simp only [cleanCost,LucasCache.total,lag,ite_eq_left hj,Nat.sub_zero]
    by_cases h1 : j = t ∧ j%2 = 1
    · have ha : trips ((t+1)*3) = trips (j*3)+1 := by unfold trips; omega
      rw [ha,add_mul,one_mul]
      unfold D at hd
      rw [ite_eq_left (show j*3%2 = 1 by omega),ite_eq_left (show True ∧ j = t ∧ j%2 = 1 from ⟨trivial,h1⟩)]
      omega
    by_cases h2 : j%2 = 1
    · have ha : trips (j*3)+3 ≤ trips ((t+1)*3) := by unfold trips; omega
      have hb := Nat.mul_le_mul_right D ha
      rw [add_mul] at hb
      unfold D at *
      split_ifs <;> omega
    · have ha : trips (j*3)+1 ≤ trips ((t+1)*3) := by unfold trips; omega
      have hb := Nat.mul_le_mul_right D ha
      rw [add_mul,one_mul] at hb
      unfold D at *
      split_ifs <;> omega
  · have ha : trips (j*4)+2 ≤ trips ((t+1)*4) := by unfold trips; omega
    have hb := Nat.mul_le_mul_right (cost (bits K) (4-2)) ha
    rw [add_mul] at hb
    have hc : 0 < cost (bits K) (4-2) := by unfold cost; omega
    simp only [cleanCost,LucasCache.total,lag,ite_eq_left hj,Nat.sub_zero]
    split_ifs <;> omega

/-- 六列起，提前命中即使独自承担起点检测和完整恢复也能节省指令。 -/
theorem net_gain {K N t j : ℕ} (hn : 6 ≤ N) (hj : j ≤ t) :
    cost (bits K) N + cleanCost K N t j < LucasCache.total K 2 N (t+1) := by
  let D := cost (bits K) (N-2)
  by_cases h6 : N = 6
  · subst N
    have ha : trips (j*6)+3 ≤ trips ((t+1)*6) := by unfold trips; omega
    have hb := Nat.mul_le_mul_right (cost (bits K) (6-2)) ha
    rw [add_mul] at hb
    have hc : cost (bits K) 6 < 3*cost (bits K) (6-2) := by unfold cost; omega
    simp only [cleanCost,LucasCache.total,lag,ite_eq_left hj,Nat.sub_zero]
    split_ifs <;> omega
  have hn' : 7 ≤ N := by omega
  have h1 : 2*cost (bits K) N < 3*D := by
    unfold D cost bits
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn'
    rw [show 7+m-2=5+m by omega]
    nlinarith
  have h2 : trips (j*N)+3 ≤ trips ((t+1)*N) := by
    rw [add_mul,one_mul]
    have := Nat.mul_le_mul_right N hj
    unfold trips
    omega
  have h3 := Nat.mul_le_mul_right D h2
  rw [add_mul] at h3
  unfold cleanCost LucasCache.total
  unfold D at *
  split <;> omega

theorem width :
    LucasCache.total 16384 2 9 1 = 7078197 ∧
    cleanCost 16384 9 1 1 = 8847746 ∧
    LucasCache.total 16384 2 9 2 = 12583462 ∧
    LucasCache.total 7 2 3 2 < cleanCost 7 3 1 1 := by
  decide


/-- 单列往返附带的监视状态数，包含不可达组合。 -/
theorem watch_size (K : ℕ) :
    Fintype.card (Small K) = 1 + (2^K)^2 + (2^K)^4 +
      (4*2^K+2)^2 * (4*2^K+4)^2 := by
  let eqv : Small K ≃ Unit ⊕ (Digit K × Digit K) ⊕
      (Digit K × Digit K × Digit K × Digit K) ⊕
      ((Bool → LucasWatch.Factor K) × (Bool → Option (LucasWatch.Debt K))) :=
    { toFun := fun
        | .empty => .inl ()
        | .first x p => .inr (.inl (x,p))
        | .pair x p y q => .inr (.inr (.inl (x,p,y,q)))
        | .sparse idx debt => .inr (.inr (.inr (idx,debt)))
      invFun := fun
        | .inl _ => .empty
        | .inr (.inl (x,p)) => .first x p
        | .inr (.inr (.inl (x,p,y,q))) => .pair x p y q
        | .inr (.inr (.inr (idx,debt))) => .sparse idx debt
      left_inv := by intro s; cases s <;> rfl
      right_inv := by rintro (_|(_|(_|_))) <;> rfl }
  rw [Fintype.card_congr eqv,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,
    Fintype.card_prod (Bool → LucasWatch.Factor K),Fintype.card_fun,Fintype.card_fun]
  simp only [Digit,LucasWatch.Factor,LucasWatch.Debt,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    Fintype.card_bool,Fintype.card_option]
  unfold LucasWatch.cap
  ring

theorem watch_bits (K : ℕ) (hk : 5 ≤ K) :
    2^(4*K+8) < Fintype.card (Small K) ∧ Fintype.card (Small K) ≤ 2^(4*K+9) := by
  rw [watch_size,pow_add,pow_add 2 (4*K) 9,mul_comm 4 K,pow_mul]
  have h : 32 ≤ 2^K := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
  rw [hm]
  constructor <;> nlinarith [Nat.zero_le (m^3),Nat.zero_le (m^4)]

end BitRace.EF.Criterion.LucasStop
