import RaceFeedEngine

/-! 本轮开头 B 栈余下 L 列。消耗一列后，所有临时写入都在其余列上方。
    最后一轮还要读取 B 栈的结束标记。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)
namespace Stream
open LucasSweep (bits Codec ready boot)

def unit (K N : ℕ) := bits K+1+cost (bits K) N
def time (K N : ℕ) := N*unit K N+1

variable {K N x y n : ℕ} (e : Full K) (d : Codec K) (u a b : Bits)

structure Link {S : Type} (P : S → Cmd S) (d : Codec K) (ι : State K → S) (exit : Bool → S) : Prop where
  inside : ∀ v, Connected P (attach (layer d) (watch d)) (ι ∘ scan v)
  get : ∀ {u a b : Bits} {t : Replay.Tree} (s r : Debt) (j : Bool) (c : Column3 K),
    Runs P (ι (head d s r j c)) u a b t →
    Runs P (ι (.inl (s,r,j,none))) u a (true::(c.val++b)) (timed (bits K+1) t)
  done : ∀ v, P (ι (.inr (.inr (.inl v))))=.getB (fun _ => exit v)

theorem relay {S : Type} {P : S → Cmd S} {ι : State K → S} {exit : Bool → S} {tree : Replay.Tree}
    (link : Link P d ι exit) (ho : Odd n) (hR : 4*n≤(2^K)^N) (hx : x<2*n) (hy : y<2*n)
    (L i : ℕ) (hi : i+L=N) (pos : 0<L)
    (z p : ℕ) (s r : Debt) (l : List (Column3 K))
    (hs : Fits z p (x/(2^K)^i) s)
    (hl : l.length=N) (hr : (pass (correct d) r l).2=input e d N x y n i)
    (rest : Runs P (exit (Narrow.hit n x y)) u (stack (ready d N (Mont.running K n x y N) n) a) b tree) :
    Runs P (ι (.inl (s,r,decide (i=0),none))) u (stack l a) (stack (ready d L z p) b)
      (timed (L*unit K N+1) tree) := by
  induction L generalizing i z p s r l with
  | zero => omega
  | succ L ih =>
    have hn : 0<n := by omega
    have hs' := digitStep (K:=K) hs
    dsimp only at hs'
    obtain ⟨_,hm,hw⟩ := round e d hn hR hx hy (show i<N by omega)
    let c := d (digit K z,digit K p,0,false)
    let s' := (changeDigit (digit K z) (digit K p) s).1
    have eq : stack (ready d (L+1) z p) b =
        true::(c.val++stack (ready d L (z/2^K) (p/2^K)) b) := by simp [stack,ready,Sweep.layout,c]
    have startEq : head d s r (decide (i=0)) c =
        scan s' (.enter false ((r,init K x i),Hardware.init)) := by
      simp only [head,c,Equiv.symm_apply_apply,hs'.1,init,s']
    rw [eq,show (L+1)*unit K N+1=(bits K+1)+(cost (bits K) N+(L*unit K N+1)) by
      rw [Nat.succ_mul];unfold unit;omega,timed_add,timed_add (cost _ _)]
    apply link.get
    rw [startEq,←congrArg (cost (bits K)) hl]
    apply both_runs (link.inside s') l (q:=((r,init K x i),Hardware.init))
    simp only [Function.comp_apply,attached,lifted,hr,hw]
    rw [scan]
    by_cases last : i+1=N
    · have hz := Mont.redc ho hR hx hy
      rw [ite_eq_left last,ite_eq_left (hm.mpr last),classify d e hn hR hz.1]
      have he : decide ((Mont.running K n x y N:ZMod n)≠0)=Narrow.hit n x y := by
        have hu := (ZMod.isUnit_iff_coprime ((2^K)^N) n).mpr
          (((Nat.coprime_two_left.mpr ho).pow_left K).pow_left N)
        have t := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz.2
        rw [Nat.cast_mul,Nat.cast_mul] at t
        apply Bool.eq_iff_iff.mpr
        rw [Narrow.hit,decide_eq_true_eq,decide_eq_true_eq,←t]
        exact ⟨fun ne bad => ne (hu.mul_left_cancel (bad.trans (mul_zero _).symm)),
          fun ne bad => ne (by rw [bad,mul_zero])⟩
      rw [he,show L=0 by omega,zero_mul,zero_add,timed_succ]
      exact Runs.getB (j:=fun _ => exit (Narrow.hit n x y)) (link.done _) rest
    · rw [ite_eq_right last,ite_eq_right (mt hm.mp last)]
      have t := ih (i+1) (by omega) (by omega) (z/2^K) (p/2^K) s' none
        (input e d N x y n (i+1)) (by rw [pow_succ,←Nat.div_div_eq_div_mul];exact hs'.2)
        (round e d hn hR hx hy (show i+1<N by omega)).1 (plain d _)
      simpa only [Nat.succ_ne_zero,decide_false] using t


theorem rounds (ho : Odd n) (hR : 4*n≤(2^K)^N) (hx : x<2*n) (hy : y<2*n)
    (L i : ℕ) (hi : i+L=N) (pos : 0<L)
    (z p : ℕ) (s r : Debt) (l : List (Column3 K))
    (hs : Fits z p (x/(2^K)^i) s)
    (hl : l.length=N) (hr : (pass (correct d) r l).2=input e d N x y n i) :
    Runs (machine d) (.inl (s,r,decide (i=0),none)) u (stack l a) (stack (ready d L z p) b)
      (timed (L*unit K N+1) (.halt (Narrow.hit n x y))) := by
  have h : Link (machine d) d id (fun v => .inr (.inr (.inr v))) :=
    ⟨connected d,fun s r j c => fetch d s r j c,fun _ => rfl⟩
  exact relay e d u a b h ho hR hx hy L i hi pos z p s r l hs hl hr (.halt rfl)

end Stream
end BitRace.OrbitEnd.Feed
