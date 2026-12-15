import RaceFeedClock

/-! 参照 LucasSweep 的三轨模拟，把每轮使用的乘数块改为外部给定。
    热点只在第一轮注入，不再要求两个乘数相同。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)

namespace Stream
open LucasSweep (Codec bits ready boot Triple pack back)
variable {K N i n x y : ℕ}

def send (q : Mont.State K) (w : Triple K) : Mont.State K × Triple K :=
  let (v,p,z,h) := w
  let seed := q.fresh && q.mark
  let r := Mont.send (if seed then Mont.initial K else q)
    (q.part, v, p, z, seed || h)
  (r.1,r.2.2)

def step (d : Codec K) (dir : Bool) : Rule (Mont.State K) (bits K) :=
  fun q c => if dir then
    let r := LucasSweep.back q (d.symm (revCol c))
    (r.1,revCol (d r.2))
  else
    let r := send q (d.symm c)
    (r.1,d r.2)


private def pick (e : Full K) (a : Digit K) : List (Column (MulDigit.width K)) → Digit K
  | [] => a
  | c :: cs =>
    let (_,v,_,_,h) := e.symm c
    if h then v else pick e a cs

private theorem reset (e : Full K) (d : Codec K) (N x y n t : ℕ) :
    (rows e N x y n t 0).map (pack e d true) = ready d N t n := by
  induction N generalizing x y n t with
  | zero => rfl
  | succ N ih => simp [rows,pack,lane,ready,ih]

private theorem tail_send (e : Full K) (d : Codec K) (q : Mont.State K)
    (hf : q.fresh = false) (cs : List (Column (MulDigit.width K))) :
    walk (step d false) q (cs.map (pack e d false)) =
      let r := walk (Mont.forward e) q cs
      (r.1, r.2.map (pack e d false)) := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨⟨a,v,p,z,h⟩,rfl⟩ := e.surjective c
    let r := Mont.send q (a,v,p,z,h)
    have hs : step d false q (pack e d false (e (a,v,p,z,h))) =
        (r.1,pack e d false (e r.2)) := by
      simp [step,pack,send,r,Mont.send,Mont.select,hf]
    have hu : Mont.forward e q (e (a,v,p,z,h)) = (r.1,e r.2) := by simp [Mont.forward,r]
    simp only [List.map_cons,walk,hs,hu,ih r.1 (by rfl)]

def input (e : Full K) (d : Codec K) (N x y n i : ℕ) :=
  if i = 0 then ready d N y n else (Mont.frame e N x y n i).map (pack e d false)

def init (K x i : ℕ) :=
  boot (decide (i = 0)) (digit K (x/(2^K)^i))

private theorem forward (e : Full K) (d : Codec K) (hi : i < N) :
    walk (step d false) (init K x i) (input e d N x y n i) =
      let r := walk (Mont.forward e) (Mont.initial K) (Mont.frame e N x y n i)
      (r.1,r.2.map (pack e d false)) := by
  cases N with
  | zero => omega
  | succ N =>
    cases i with
    | zero =>
      have hr (x v p : ℕ) :
          ready d N v p = (rows e N x v p 0 0).map (pack e d false) := by
        clear hi
        induction N generalizing v p x with
        | zero => rfl
        | succ N ih => simp [ready,rows,pack,lane,digit];exact ih _ _ _
      simp only [input,ite_true,ready,hr (x/2^K),init,Mont.frame,pow_zero,Nat.div_one,Mont.running,
        rows,walk,Mont.forward,Equiv.symm_apply_apply,List.map_cons]
      rw [tail_send e d _ (by rfl)]
      simp [pack,lane,step,send,boot,Mont.initial,Mont.send,Mont.select,digit]
    | succ i =>
      simp only [input,Nat.succ_ne_zero,ite_false,init,Mont.frame,rows,List.map_cons,walk,
        Mont.forward,Equiv.symm_apply_apply]
      rw [tail_send e d _ (by rfl)]
      simp [pack,lane,step,send,boot,Mont.initial,Mont.send,Mont.select]

private def ret {w : ℕ} (g : Rule (Mont.State K) w) (q : Mont.State K)
    (cs : List (Column w)) :=
  let u := walk g q (flip cs)
  (u.1,flip u.2)

private theorem ret_cons {w : ℕ} (g : Rule (Mont.State K) w) (q : Mont.State K)
    (c : Column w) (cs : List (Column w)) :
    ret g q (c :: cs) =
      let r := ret g q cs
      let h := g r.1 (revCol c)
      (h.1,revCol h.2 :: r.2) := by
  have endStep (s : Mont.State K) (l : List (Column w)) :
      walk g s (l ++ [revCol c]) =
        let u := walk g s l
        let v := g u.1 (revCol c)
        (v.1,u.2 ++ [v.2]) := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih => simp only [List.cons_append,walk,ih]
  simp [ret,Sweep.flip,endStep]

private theorem backward (e : Full K) (d : Codec K) (q : Mont.State K)
    (cs : List (Column (MulDigit.width K))) :
    let v := ret (Mont.reverse e) q cs
    let w := ret (step d true) q (cs.map (pack e d false))
    v.1.mark = q.mark ∧ w.1 = {v.1 with prior := pick e q.prior v.2} ∧
      w.2 = v.2.map (pack e d q.mark) := by
  induction cs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨⟨a,v,p,z,h⟩,rfl⟩ := e.surjective c
    obtain ⟨hm,hs,hw⟩ := ih
    simp only [List.map_cons,ret_cons,hs,hw,Mont.reverse,step,Mont.rev_rev,
      Equiv.symm_apply_apply,ite_true,pack,LucasSweep.back,Mont.back,hm,pick]
    exact ⟨trivial,rfl,rfl⟩

private theorem simulate (e : Full K) (d : Codec K) (hi : i < N) :
    let v := both (Mont.rule e) (Mont.initial K) (Mont.frame e N x y n i)
    let w := both (step d) (init K x i) (input e d N x y n i)
    w.1.mark = v.1.mark ∧ (∃ a, w.1.prior = pick e a v.2) ∧
      w.2 = v.2.map (pack e d v.1.mark) := by
  let f := walk (Mont.forward e) (Mont.initial K) (Mont.frame e N x y n i)
  let g := walk (step d false) (init K x i) (input e d N x y n i)
  have hg : g = (f.1,f.2.map (pack e d false)) := forward e d hi
  let v := ret (Mont.reverse e) f.1 f.2
  change (ret (step d true) g.1 g.2).1.mark = v.1.mark ∧
    (∃ a, (ret (step d true) g.1 g.2).1.prior = pick e a v.2) ∧
    (ret (step d true) g.1 g.2).2 = v.2.map (pack e d v.1.mark)
  rw [hg]
  obtain ⟨hm,hs,hw⟩ := backward e d f.1 f.2
  dsimp only
  unfold v
  rw [hs,hm,hw]
  exact ⟨rfl,⟨_,rfl⟩,rfl⟩


theorem round (e : Full K) (d : Codec K) (hn : 0<n) (hR : 4*n≤(2^K)^N)
    (hx : x<2*n) (hy : y<2*n) (hi : i<N) :
    let w := both (step d) (init K x i) (input e d N x y n i)
    (input e d N x y n i).length=N ∧ (w.1.mark=true ↔ i+1=N) ∧
    w.2=if i+1=N then ready d N (Mont.running K n x y N) n else input e d N x y n (i+1) := by
  obtain ⟨hm,_,hw⟩ := simulate (x:=x) (y:=y) (n:=n) e d hi
  obtain ⟨r,m⟩ := Mont.round e hn hR hx hy hi
  refine ⟨?_,by rw [hm];exact m,?_⟩
  · unfold input
    split
    · exact Zip.len _ _ _ _
    · rw [List.length_map,Mont.frame,length_rows]
  rw [hw,r]
  split
  next h =>
    rw [m.mpr h,h,Mont.finish e y n (by omega : x<(2^K)^N),reset]
  next h =>
    rw [Bool.eq_false_iff.mpr (mt m.mp h),input,ite_eq_right (by omega : i+1≠0)]

end Stream
end BitRace.OrbitEnd.Feed
