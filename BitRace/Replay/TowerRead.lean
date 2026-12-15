import BitRace.Replay.TowerCells

/-! 每读满一块，向两栈各写一列。EOF 也触发一次写列，随后搬空 B。 -/
namespace BitRace.Tower.Load
open EF.Criterion.MulDigit EF.Criterion.Sweep Replay
open BitRace.Frame (val buf buf_val val_lt val_append count)

variable {K : ℕ} {S : Type} {e : Lane K ≃ Column (width K)}
  {P : S → Cmd S} {i : State K → S} {exit : S} {x c d : ℕ}
  {u a b : Bits} {tree : Tree}

def ticks (K : ℕ) (pre l b : Bits) :=
  l.length+2+4*(width K+1)*count K (pre++l)+2*b.length

theorem restore (col : Column (width K)) (cs : List (Column (width K))) (b : Bits) :
    (col.val.reverse ++ true::b).reverse ++ stack cs [] = b.reverse ++ stack (col::cs) [] := by
  simp [stack,layout,List.append_assoc]

theorem collect (h : Wired e x c d P i exit) (fit : x+c<2^K) (first : Bool)
    (k : ℕ) (pre l : Bits) (short : pre.length<K)
    (ok : low first d ≤ val (pre++l)%2^K)
    (r : Runs P exit [] (b.reverse ++ stack (cells e x c d first (pre++l) k) []) [] tree) :
    Runs P (i (.read first (buf K pre))) l (stack (List.replicate k (zero e)) []) b
      (timed (ticks K pre l b) tree) := by
  induction l generalizing pre k b first with
  | nil =>
    let j := cell e x c d first pre
    let z := List.replicate k (zero e)
    rw [List.append_nil,tiny e first fit d k short,← restore] at r
    have done := drain h r
    have save := emit h false j (u:=[]) (a:=stack z []) (b:=b) (by
      simp only [Bool.false_eq_true,ite_false]
      simpa only [stack,layout,List.cons_append,List.append_assoc] using done)
    have ct : count K pre = 1 := by rw [count,Nat.div_eq_of_lt short]
    have hc := j.property
    rw [ticks,List.append_nil,ct,List.length_nil,
      show 0+2+4*(width K+1)*1+2*b.length =
        2*(width K+1)+(2*(j.val.reverse++true::b).length+1)+1 by
          rw [List.length_append,List.length_reverse,List.length_cons,hc];omega,
      timed_succ,timed_add]
    refine .read (h _) ?_
    rw [buf_val short.le]
    exact save
  | cons v l ih =>
    let f := pre++[v]
    have hf : f.length=pre.length+1 := by simp [f]
    have part : pre++v::l=f++l := by simp [f]
    rw [part] at r ok
    rw [ticks,List.length_cons,part]
    by_cases full : f.length=K
    · have hk : 0<K := by omega
      let j := cell e x c d first f
      let z := List.replicate k (zero e)
      rw [chunk e first fit k hk full ok,← restore] at r
      have next := ih (b:=j.val.reverse++true::b) false (k+1) [] (by simpa) (Nat.zero_le _) r
      have save := emit h true j (u:=l) (a:=stack z []) (b:=b) (by
        simpa only [ite_true,List.replicate_succ,stack,layout,List.cons_append,List.append_assoc]
          using next)
      rw [Frame.count_step hk f l full,
        show l.length+1+2+4*(width K+1)*(count K l+1)+2*b.length =
          2*(width K+1)+ticks K [] l (j.val.reverse++true::b)+1 by
            rw [ticks,List.nil_append,List.length_append,List.length_reverse,List.length_cons,
              j.property,Nat.mul_succ];omega,timed_succ,timed_add]
      refine .read (h _) ?_
      rw [buf_val short.le,List.head?_cons,input,ite_eq_left full]
      exact save
    · rw [show l.length+1+2+4*(width K+1)*count K (f++l)+2*b.length=ticks K f l b+1 by
            unfold ticks;omega,timed_succ]
      refine .read (h _) ?_
      rw [buf_val short.le,List.head?_cons,input,ite_eq_right full]
      exact ih first k f (by omega) ok r

end BitRace.Tower.Load
