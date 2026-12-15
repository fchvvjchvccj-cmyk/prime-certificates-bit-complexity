import LucasReach
import LucasTrace

/-! 标准三轨帧的前缀按完整帧的一个原像和长度编码。读完之前只使用已读前缀。
输出可选择原栈或另一栈，两个方向均从最高位开始压回。 -/
namespace BitRace.EF.Criterion.LucasTrie
open BitRace.Replay Sweep LucasSweep
open LucasCache (span)
open LucasWatch (Verdict)
open LucasTrace (pack unpack)

variable {K N x n : ℕ} {S : Type} {u a b : Bits} {tree : Tree}

abbrev Seed (K N : ℕ) := Fin ((2^K)^N) × Fin ((2^K)^N)
abbrev Cursor (K N : ℕ) := Seed K N × Fin (span K N+1)
abbrev Addr (K N : ℕ) (S : Type) := Cursor K N ⊕ (Bool × Verdict × Cursor K N) ⊕ S

def seed (K N x n : ℕ) : Seed K N :=
  (⟨x % (2^K)^N,Nat.mod_lt _ (by positivity)⟩,⟨n % (2^K)^N,Nat.mod_lt _ (by positivity)⟩)

variable (d : Codec K)

def frame (s : Seed K N) := layout (ready d N s.1.val s.2.val)
def front (c : Cursor K N) := (frame d c.1).take c.2.val
def back (c : Cursor K N) := (front d c).reverse

theorem frameLength (s : Seed K N) : (frame d s).length = span K N := by
  simp [frame,layout_length,LucasCache.size,span]

theorem frameSeed (hx : x < (2^K)^N) (hn : n < (2^K)^N) :
    frame d (seed K N x n) = layout (ready d N x n) := by
  simp [frame,seed,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hn]

theorem unique : Function.Injective (frame (N := N) d) := by
  intro s t h
  have g := congrArg (LucasCache.unpack (bits K) N) h
  rw [frame,frame,LucasCache.decode _ (by rw [LucasCache.size]),
    LucasCache.decode _ (by rw [LucasCache.size])] at g
  obtain ⟨e,f⟩ := LucasReach.recover d s.1.isLt t.1.isLt s.2.isLt t.2.isLt g
  exact Prod.ext (Fin.ext e) (Fin.ext f)

private theorem seen (s : Seed K N) (l r : Bits) (h : l++r = frame d s) :
    l ∈ Set.range (front (N := N) d) := by
  have hl : l.length ≤ span K N := by
    have g := frameLength d s
    rw [← h,List.length_append] at g
    omega
  refine ⟨(s,⟨l.length,by omega⟩),?_⟩
  simp [front,← h]

noncomputable section
variable (start : Seed K N → Addr K N S) (dst : Bool) (exit : Verdict → S)
    (next : S → Cmd (Addr K N S))

def load (l : Bits) : Addr K N S :=
  if l.length < span K N then .inl (pack (front d) default l)
  else start (pack (frame d) default l)

def emit (f : Verdict) : Bits → Addr K N S
  | [] => .inr (.inr (exit f))
  | c::l => .inr (.inl (c,f,pack (back d) default l))

def code : Addr K N S → Cmd (Addr K N S)
  | .inl p => .getA (fun o => load d start (front d p ++ [o.getD false]))
  | .inr (.inl (c,f,p)) =>
    if dst then .putB c (emit d exit f (back d p)) else .putA c (emit d exit f (back d p))
  | .inr (.inr s) => next s

private theorem feed (s : Seed K N) (l r : Bits) (h : l++r = frame d s)
    (rest : Runs (code d start dst exit next) (start s) u a b tree) :
    Runs (code d start dst exit next) (load d start l) u (r++a) b (timed r.length tree) := by
  induction r generalizing l with
  | nil =>
    rw [List.append_nil] at h
    have eq := unique (N := N) d (unpack (frame d) default (show l ∈ Set.range (frame (N := N) d) from ⟨s,h.symm⟩) |>.trans h)
    rw [load,ite_eq_right (by rw [h,frameLength];omega),eq]
    exact rest
  | cons c r ih =>
    have hl := frameLength d s
    rw [← h,List.length_append,List.length_cons] at hl
    rw [load,ite_eq_left (by omega),List.length_cons,timed_succ]
    have eq : code d start dst exit next (.inl (pack (front d) default l)) =
        .getA (fun o => load d start (l ++ [o.getD false])) := by
      rw [code,unpack _ _ (seen d s l (c::r) h)]
    exact Runs.getA eq (ih (l++[c]) (by simpa using h))

theorem read (s : Seed K N) (rest : Runs (code d start dst exit next) (start s) u a b tree) :
    Runs (code d start dst exit next) (load d start []) u (frame d s ++ a) b
      (timed (span K N) tree) := by
  simpa only [frameLength] using feed d start dst exit next s [] (frame d s) rfl rest

def delivered (dst : Bool) (P : Addr K N S → Cmd (Addr K N S)) (q : Addr K N S)
    (u a b l : Bits) (tree : Tree) :=
  Runs P q u (if dst then a else l++a) (if dst then l++b else b) tree

private theorem drain (s : Seed K N) (f : Verdict) (r t : Bits) (h : r.reverse++t = frame d s)
    (rest : delivered dst (code d start dst exit next) (.inr (.inr (exit f))) u a b r.reverse tree) :
    Runs (code d start dst exit next) (emit d exit f r) u a b (timed r.length tree) := by
  induction r generalizing a b t with
  | nil => simpa [delivered,emit,timed] using rest
  | cons c r ih =>
    have h' : r.reverse++(c::t) = frame d s := by simpa using h
    have hr : r ∈ Set.range (back (N := N) d) := by
      obtain ⟨q,hq⟩ := seen d s _ _ h'
      exact ⟨q,by rw [back,hq,List.reverse_reverse]⟩
    rw [emit,List.length_cons,timed_succ]
    cases dst
    · apply Runs.putA (show code d start false exit next _ =
          .putA c (emit d exit f r) from
          (show code d start false exit next (.inr (.inl (c,f,pack (back d) default r))) = _ by
            simp [code,unpack _ _ hr]))
      apply ih _ h'
      simpa [delivered] using rest
    · apply Runs.putB (show code d start true exit next _ =
          .putB c (emit d exit f r) from
          (show code d start true exit next (.inr (.inl (c,f,pack (back d) default r))) = _ by
            simp [code,unpack _ _ hr]))
      apply ih _ h'
      simpa [delivered] using rest

theorem write (s : Seed K N) (f : Verdict)
    (rest : delivered dst (code d start dst exit next) (.inr (.inr (exit f))) u a b (frame d s) tree) :
    Runs (code d start dst exit next) (emit d exit f (frame d s).reverse) u a b
      (timed (span K N) tree) := by
  simpa only [List.length_reverse,frameLength] using
    drain d start dst exit next s f (frame d s).reverse [] (by simp) (by simpa using rest)
end
end BitRace.EF.Criterion.LucasTrie
