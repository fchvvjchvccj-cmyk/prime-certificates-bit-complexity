import RaceFeedLoaded

/-! 从未减二的普通迹直接进入。若上游交付蒙哥马利缩放值，必须先核验其比例。 -/
namespace BitRace.OrbitEnd.Feed
open EF.Criterion Replay Sweep MulDigit Inline
open Inline.Hardware (Full)
open LucasWatch (attach attached)

open Joint PlusTrace
open LucasSweep (Codec)

def traces (w : Joint.Cert) (n : ℕ) :=
  w.L.dedup.map fun v => (pair (w.a:ZMod n) (w.H/v)).1.val

variable {w : Joint.Cert} {n x y X Y : ℕ}

def Inputs (w : Joint.Cert) (n x y : ℕ) : Mode → Prop
  | none => rightDigits w n=[x,y]
  | some (a,b) => a=0 ∧ b=0 ∧ traces w n=[x,y]

theorem diff [NeZero n] (hn : 2≤n) (x : ℕ) :
    ((x+n-2:ℕ):ZMod n)=(x:ZMod n)-2 := by
  rw [Nat.cast_sub (by omega : 2≤x+n),Nat.cast_add,ZMod.natCast_self,add_zero,Nat.cast_ofNat]

theorem tracePair (p : readySix w n=true) (v : traces w n=[x,y]) :
    2≤n ∧ Odd n ∧ x<n ∧ y<n ∧ Narrow.hit n (x+n-2) (y+n-2)=w.run n := by
  rw [readySix,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨l,h,ls,s,b,eq⟩ := p
  have lay := l
  rw [Cert.layout,decide_eq_true_eq] at lay
  have hn := lay.1
  let : NeZero n := ⟨by omega⟩
  have le : ∀ t ∈ traces w n, t<n := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    exact ZMod.val_lt _
  rw [v] at le
  refine ⟨hn,Nat.odd_iff.mpr lay.2.1,le x (by simp),le y (by simp),?_⟩
  have m : (traces w n).map (fun i : ℕ => (i:ZMod n)-2) = w.L.dedup.map (delta n w.H w.a) := by
    simp only [traces,List.map_map,Function.comp_def,ZMod.natCast_zmod_val]
    rfl
  have prod : positive w n=((x:ZMod n)-2)*(y-2) := by rw [positive,←m,v];simp
  rw [←runEq,←fastEq w n h ls,Inline.fast]
  simp [Narrow.hit,prod,l,s,b,eq,diff hn]

theorem valid {s : Mode} (p : readySix w n=true) (v : Inputs w n x y s) :
    ∃ X Y, Rel x y n X Y s ∧ Odd n ∧ X<2*n ∧ Y<2*n ∧ Narrow.hit n X Y=w.run n := by
  cases s with
  | none => exact ⟨x,y,⟨rfl,rfl⟩,rightPair p v⟩
  | some t =>
    obtain ⟨a,b⟩ := t
    obtain ⟨rfl,rfl,h⟩ := v
    obtain ⟨hn,ho,hx,hy,he⟩ := tracePair p h
    exact ⟨_,_,rawRel hn x y,ho,by omega,by omega,he⟩

theorem packedRun {K N : ℕ} {s : Mode} (e : Hardware.Full K) (d : Codec K)
    (u a b : Bits) (hN : 0<N) (hR : 4*n≤(2^K)^N)
    (p : readySix w n=true) (v : Inputs w n x y s) :
    Runs (table e d) (entry (s,true)) u (stack (packed d N x y n) a) b
      (timed (ticks K N) (.halt (w.run n))) := by
  obtain ⟨X,Y,r,o,hx,hy,h⟩ := valid p v
  rw [←h]
  exact halt e d u a b r hN o hR hx hy

end BitRace.OrbitEnd.Feed
