import RaceInlineLayer

namespace BitRace.OrbitEnd.Inline.Hardware
open EF.Criterion Replay Sweep MulDigit

variable {K N x y n f g : ℕ} (e : Full K) (d : Codec K)

theorem mark (q : Mont.State K) (l : List (Col K)) :
    (walk (Mont.reverse e) q l).1.mark=q.mark := by
  induction l generalizing q with
  | nil => rfl
  | cons c l ih => rw [walk];exact ih _

theorem transfer (q : Mont.State K) (l : List (Col K)) (u : List (Spare K))
    (h : l.length=u.length) :
    both (rule e d) q (List.zipWith (join d) l u) =
      let v := both (Mont.rule e) q l
      (v.1,List.zipWith (changeCol e d v.1.mark) v.2 u) := by
  have h₁ : (walk (Mont.forward e) q l).2.length=u.length := by rw [length_walk,h]
  have h₂ : (Sweep.flip (walk (Mont.forward e) q l).2).length=u.reverse.length := by
    rw [flip_length,h₁,List.length_reverse]
  have h₃ : (walk (Mont.reverse e) (walk (Mont.forward e) q l).1
      (Sweep.flip (walk (Mont.forward e) q l).2)).2.length=u.reverse.length := by
    rw [length_walk,h₂]
  have rr (g : Col K → Spare K → Wide K) : rev (rev g)=g := by
    funext c s;simp [rev,Mont.rev_rev]
  simp only [both,Mont.rule,ite_true,Bool.false_eq_true,ite_false,front e d q l u h,
    flipped _ _ _ h₁,back e d _ _ _ h₂,flipped _ _ _ h₃,rr,List.reverse_reverse,mark]

def spare (K : ℕ) : ℕ → ℕ → ℕ → ℕ → List (Spare K)
  | 0,_,_,_ => []
  | N+1,f,g,m => (digit K f,digit K g,decide (m%2=1)) ::
    spare K N (f/2^K) (g/2^K) (m/2)

theorem length (K N f g m : ℕ) : (spare K N f g m).length=N := by
  induction N generalizing f g m with
  | zero => rfl
  | succ N ih => simp [spare,ih]

def frame (N x y n f g i : ℕ) :=
  List.zipWith (join d) (Mont.frame e N x y n i) (spare K N f g 1)

def entry (N x y n f g : ℕ) := frame e d N x y n f g 0

theorem size (N x y n f g i : ℕ) : (frame e d N x y n f g i).length=N := by
  rw [frame,List.length_zipWith,Mont.frame,length_rows,length,min_self]

theorem reset (N y n z f g m : ℕ) :
    List.zipWith (changeCol e d true) (rows e N 0 y n z 0) (spare K N f g m) =
    List.zipWith (join d) (rows e N z f n 0 m) (spare K N g g m) := by
  induction N generalizing y n z f g m with
  | zero => rfl
  | succ N ih =>
    simp only [rows,spare,Nat.zero_div,List.zipWith_cons_cons,ih,List.cons.injEq,and_true]
    simp [join,lane,changeCol,digit]

theorem round (hn : 0<n) (hR : 4*n≤(2^K)^N) (hx : x<2*n) (hy : y<2*n)
    (f g : ℕ) {i : ℕ} (hi : i<N) :
    let v := both (rule e d) (Mont.initial K) (frame e d N x y n f g i)
    (v.1.mark=true ↔ i+1=N) ∧
    v.2=if i+1=N then entry e d N (Mont.running K n x y N) f n g g
      else frame e d N x y n f g (i+1) := by
  have hl : (Mont.frame e N x y n i).length=(spare K N f g 1).length := by
    rw [Mont.frame,length_rows,length]
  obtain ⟨hw,hm⟩ := Mont.round e hn hR hx hy hi
  simp only [frame,transfer e d _ _ _ hl,hw]
  refine ⟨hm,?_⟩
  split
  next he =>
    rw [(hm.mpr he),he,Mont.finish e y n (by omega : x<(2^K)^N),reset]
    simp only [entry,frame,Mont.frame,pow_zero,Nat.div_one,Mont.running]
  next he =>
    rw [Bool.eq_false_iff.mpr (mt hm.mp he)]
    rfl

end BitRace.OrbitEnd.Inline.Hardware
