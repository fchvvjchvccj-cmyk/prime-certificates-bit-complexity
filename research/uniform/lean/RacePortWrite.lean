import RacePortWire

/-! 每次压入一位。有效输出至多占一帧，计数器的取模分支在这些路径上不会回绕。 -/
namespace BitRace.OrbitEnd.Feed.Port
open EF.Criterion Replay Sweep Inline
open LucasSweep (Codec ready)
open LucasTrie (Seed seed frame frameSeed)
open LucasCache (span)
variable {K N n x y X Y R : ℕ} {w : Joint.Cert} {S : Type} {u a b : Bits} {tree : Replay.Tree}
noncomputable section
variable (d : Codec K) (p : Plan K N) (M : S → Cmd S) (q : S)

theorem writePart (s : Seed K N) (side : Bool) (r t : Bits)
    (eq : p.out side s=r.reverse++t) (h : r.length≤ span K N+1)
    (rest : LucasTrie.delivered side (machine d p M q) (after p q s side) u a b r.reverse tree) :
    Runs (machine d p M q) (send s side (after p q s side) r.length) u a b
      (timed r.length tree) := by
  induction r generalizing a b t with
  | nil => simpa [LucasTrie.delivered,send,timed] using rest
  | cons c r ih =>
    have step : p.out side s=r.reverse++(c::t) := by simpa using eq
    have bit : (p.out side s)[r.length]?.getD false=c := by
      rw [step,List.getElem?_append_right (by simp)]
      simp
    rw [List.length_cons] at h ⊢
    rw [send,timed_succ]
    let i : Fin (span K N+1) := ⟨r.length%(span K N+1),Nat.mod_lt _ (by omega)⟩
    have iv : i.val=r.length := Nat.mod_eq_of_lt (by omega)
    have cmd : machine d p M q (inner (s,some (side,i))) =
        (if side then Cmd.putB else Cmd.putA) c (send s side (after p q s side) r.length) := by
      change output p M q (.inl (s,some (side,i))) = _
      rw [output,iv,bit]
      cases side <;> rfl
    cases side
    · apply Runs.putA cmd
      apply ih _ step (by omega)
      simpa [LucasTrie.delivered] using rest
    · apply Runs.putB cmd
      apply ih _ step (by omega)
      simpa [LucasTrie.delivered] using rest

def beginWrite (p : Plan K N) (q : S) (s : Seed K N) :=
  send s true (first p q s) (p.out true s).length

theorem writeBoth (s : Seed K N)
    (ha : (p.out false s).length≤ span K N+1) (hb : (p.out true s).length≤ span K N+1)
    (rest : Runs M q u (p.out false s++a) (p.out true s++b) tree) :
    Runs (machine d p M q) (beginWrite p q s) u a b
      (timed ((p.out true s).length+(p.out false s).length) tree) := by
  rw [timed_add]
  have wa := writePart d p M q (a:=a) (b:=p.out true s++b) (u:=u) (tree:=tree)
    s false (p.out false s).reverse [] (by simp) (by simpa using ha)
    (by simpa [LucasTrie.delivered,after] using embed d p M q rest)
  rw [List.length_reverse] at wa
  have wb := writePart d p M q (a:=a) (b:=b) (u:=u) (tree:=timed (p.out false s).length tree)
    s true (p.out true s).reverse [] (by simp) (by simpa using hb)
    (by simpa [LucasTrie.delivered,after,first] using wa)
  rw [List.length_reverse] at wb
  exact wb

theorem accepted (s : Seed K N) (h : p.ok s=true)
    (ha : (p.out false s).length≤ span K N+1) (hb : (p.out true s).length≤ span K N+1)
    (rest : Runs M q u (p.out false s++a) (p.out true s++b) tree) :
    Runs (machine d p M q) (initial d N S) u (frame d s++false::a) b
      (timed (span K N+1+(p.out true s).length+(p.out false s).length) tree) := by
  rw [timed_add,timed_add,timed_add]
  apply LucasTrie.read d start false (fun _ => .inr q) (output p M q) s
  rw [timed_succ]
  apply Runs.getA (j:=fun _ => send s true (first p q s) (p.out true s).length)
    (by change output p M q (.inl (s,none)) = _;rw [output,ite_eq_left h])
  have r := writeBoth d p M q s ha hb rest
  rw [timed_add] at r
  exact r

theorem rejected (s : Seed K N) (h : p.ok s=false) :
    Runs (machine d p M q) (initial d N S) u (frame d s++false::a) b
      (timed (span K N) (.halt false)) := by
  apply LucasTrie.read d start false (fun _ => .inr q) (output p M q) s
  exact Runs.halt (by change output p M q (.inl (s,none)) = _;simp [output,h])

end
end BitRace.OrbitEnd.Feed.Port
