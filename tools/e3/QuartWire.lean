import tools.e3.QuartLoad

/-! 将读入器、控制带及任意已验证的拒绝核心编译到冻结代码。 -/
namespace BitRace.Replay.Composite.Third
open BitRace.EF.Criterion Sweep LucasSweep
variable {A B : Type} {K R n s : ℕ} [NeZero R]

def mapCmd (i : A → B) : Cmd A → Cmd B
  | .read j => .read (fun w => i (j w))
  | .toss j => .toss (fun w => i (j w))
  | .putA w q => .putA w (i q)
  | .putB w q => .putB w (i q)
  | .getA j => .getA (fun w => i (j w))
  | .getB j => .getB (fun w => i (j w))
  | .halt z => .halt z

theorem embed {P : A → Cmd A} {W : B → Cmd B} (i : A → B)
    (wire : ∀ q, W (i q)=mapCmd i (P q)) {u a b : Bits} {t : Tree} {q : A}
    (r : Runs P q u a b t) : Runs W (i q) u a b t := by
  induction r with
  | halt h => exact .halt (by rw [wire,h,mapCmd])
  | @read _ _ _ _ j _ h _ ih => exact .read (j:=fun w => i (j w)) (by rw [wire,h,mapCmd]) ih
  | @toss _ _ _ _ j _ _ h _ _ left right =>
    exact .toss (j:=fun w => i (j w)) (by rw [wire,h,mapCmd]) left right
  | putA h _ ih => exact .putA (by rw [wire,h,mapCmd]) ih
  | putB h _ ih => exact .putB (by rw [wire,h,mapCmd]) ih
  | @getA _ _ _ _ j _ h _ ih => exact .getA (j:=fun w => i (j w)) (by rw [wire,h,mapCmd]) ih
  | @getB _ _ _ _ j _ h _ ih => exact .getB (j:=fun w => i (j w)) (by rw [wire,h,mapCmd]) ih

abbrev Table (K R s : ℕ) [NeZero R] (A : Type) := Front K R ⊕ (Fin (s+1) ⊕ A)
def here (q : A) : Table K R s A := .inr (.inr q)
def fire (q : A) (j : ℕ) : Table K R s A :=
  if h : 0 < j ∧ j ≤ s then .inr (.inl ⟨j,Nat.lt_succ_of_le h.2⟩) else here q

def full (d : Codec K) (P : A → Cmd A) (q : A) : Table K R s A → Cmd (Table K R s A)
  | .inl v => front d Sum.inl (fire q s) v
  | .inr (.inl j) => .putB (decide (j.val < s)) (fire q (j.val-1))
  | .inr (.inr v) => mapCmd here (P v)

def tapeFor (s : ℕ) := (List.range s).map (fun i => decide (i+1<s))
theorem tapeFor_succ (j : ℕ) : tapeFor (j+1)=tape j [] := by
  rw [tapeFor,List.range_succ,List.map_append]
  have e : (List.range j).map (fun i => decide (i+1<j+1)) = List.replicate j true := by
    rw [List.eq_replicate_iff]
    simp
  rw [e]
  simp [tape]

variable (d : Codec K) (P : A → Cmd A) (q : A)
theorem launch {u a b : Bits} {t : Tree} (j : ℕ) (hj : j ≤ s)
    (h : Runs P q u a (((List.range j).map (fun i => decide (i+1<s)))++b) t) :
    Runs (full d P q) (fire (R:=R) (s:=s) q j) u a b (timed j t) := by
  induction j generalizing b with
  | zero =>
    simp only [List.range_zero,List.map_nil,List.nil_append] at h
    simp only [fire,lt_self_iff_false,false_and,↓reduceDIte]
    exact embed here (fun _ => rfl) h
  | succ j ih =>
    rw [List.range_succ,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append] at h
    rw [timed_succ,fire,dite_eq_left ⟨by omega,hj⟩]
    exact .putB rfl (ih (by omega) h)

theorem stop_time (j : ℕ) (c : Bits) :
    (timed j (.halt false)).accept c=false ∧ (timed j (.halt false)).time c=j+1 := by
  induction j with
  | zero => simp [timed,Tree.accept,Tree.time]
  | succ j ih => simp [timed_succ,Tree.accept,Tree.time,ih]

def first : Table K R s A := .inl (rdPC (0,1) [] [])
def elapsed (K b s t : ℕ) := 2*b+3*((bits K+1)*steps K b)+7+s+t

theorem loaded {t : ℕ} (hk : 0 < K) (hit : n ≡ 1 [MOD R])
    (h : ∀ x, x < 2^n.size → Runs P q [] (stack (ready d (steps K n.size) x n) [])
      (tapeFor s) (timed t (.halt false))) :
    Rejects (full d P q) (first (R:=R) (s:=s)) n.bits [] [] (elapsed K n.size s t - 1) := by
  let W := (bits K+1)*steps K n.size
  have eq : evalAt ((0,1) : Test R) (Frame.val n.bits)=1 := by
    rw [Frame.decode_bits,evalAt]
    simpa using (ZMod.natCast_eq_natCast_iff n 1 R).mpr hit
  have link : ∀ v, full d P q (Sum.inl v : Table K R s A)=front d Sum.inl (fire q s) v :=
    fun _ => rfl
  have l : n.bits.length=n.size := Nat.size_eq_bits_len _
  have gen := field link (t:=2*(W+1)+1+(s+t+1)) (b:=[]) hk [] [] hk rfl eq
  simp only [List.nil_append,List.append_nil,Frame.decode_bits,l] at gen
  unfold first elapsed
  convert gen ?_ using 1
  · unfold W
    omega
  intro x hx
  have a := launch (R:=R) d P q (b:=[]) s (le_refl s)
    (by rw [List.append_nil];exact h (Frame.val x) (by simpa [hx] using Frame.val_lt x) :
      Runs P q [] (stack (ready d (steps K n.size) (Frame.val x) n) [])
        (((List.range s).map (fun i => decide (i+1<s)))++[]) (timed t (.halt false)))
  have r := reverseBits link (stack (ready d (steps K n.size) (Frame.val x) n) []).reverse
    (a:=[]) (u:=[]) (t:=s+t+1)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,stack_len] at r
  apply r
  rw [← timed_add] at a
  exact ⟨_,a,fun c => ⟨(stop_time (s+t) c).1,(stop_time (s+t) c).2.le⟩⟩

theorem frozen [Fintype A] (K R s : ℕ) [NeZero R] (d : Codec K) (P : A → Cmd A) (q : A)
    (hk : 0 < K) :
    ∃ k, ∃ C : Code k, ∀ n t, n ≡ 1 [MOD R] →
      (∀ x, x < 2^n.size → Runs P q [] (stack (ready d (steps K n.size) x n) [])
        (tapeFor s) (timed t (.halt false))) →
      ∀ c, ∃ j ≤ elapsed K n.size s t, ∀ u,
        BitRace.run k C false n c u = if j ≤ u then some (false,[]) else none := by
  obtain ⟨k,e,entry⟩ := addresses (first (A:=A) (K:=K) (R:=R) (s:=s))
  refine ⟨k,compile e (full d P q) false,?_⟩
  intro n t hit h c
  obtain ⟨tree,r,ok⟩ := loaded d P q hk hit h
  specialize ok c
  refine ⟨tree.time c + 1,by have := Tree.time_pos tree c;omega,?_⟩
  intro u
  rw [run_eq_loop,← entry,r.ver e,ok.1]

end BitRace.Replay.Composite.Third
