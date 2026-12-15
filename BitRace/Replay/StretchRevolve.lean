import BitRace.Replay.StretchCrank

namespace BitRace.PowerClass.Stretch.Sparse.Descend.Crank
open Wheel Replay
variable {K J n p : ℕ} {S : Type} {a : Duo} {e : Wire K}
  {P : S → Cmd S} {f : PC K → S} {go : Bool → S} {w x y : Bits} {tree : Tree}

def tag (s : Bool) (p : ℕ) := if s then 2*p else p

def branch (f : PC K → S) (go : Bool → S) (s : Bool) (t : Fin 4) (J p : ℕ) (a : Duo) :=
  if s && bit ((2*p)/2^J) then go (decide (height a≤1))
  else f (atMix t (advice K J a))

theorem rotate (h : Linked P e f go) (s : Bool) (t : Fin 4) (hk : 8≤K) (hj : 0<J)
    (sz : padded (2^K) J a)
    (r : Runs P (branch f go s t J p a) w
      (stack (bed e J a n (tag s p)) x) y tree) :
    Runs P (f (start K s t)) w
      (stack (bed e J a n p) x) y (timed (Mont.cycle K J) tree) := by
  let q := glance0 K
  let v := viewed e s q J a n p
  have key : writeInfo v=advice K J a := true_info _ _ hj _ _ _
  have last : v.2.2.2=bit ((2*p)/2^J) := by
    unfold v
    rw [last_tag]
    simp [q,glance0]
  have yes : v.2.2.1=decide (height a≤1) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simpa [v,q,glance0] using unit_flag e s q hk sz n p
  have next : after f go s t v=branch f go s t J p a := by
    rw [after,key,last,yes,branch]
  have l : Slide.Linked P (observe e s) (f ∘ PC.scan s t) (after f go s t) :=
    fun l => h (.scan s t l)
  have eq : Slide.flow (observe e s) q (bed e J a n p) = (v,bed e J a n (tag s p)) := by
    refine Prod.ext rfl ?_
    change (Slide.flow _ _ _).2=bed e J a n _
    rw [on_bed]
    simp [shifted,q,glance0,tag]
  rw [← next] at r
  have u := Slide.stage l _ _ eq (by simp only [size_bed]) r
  rw [size_bed] at u
  exact u

theorem turn (h : Linked P e f go) (t : Fin 4) (hk : 8≤K) (hj : 0<J)
    (sz : padded (2^K) J a) (ho : odd a)
    (r : Runs P (branch f go (decide (t=3)) (t+1) J p (jump K J a)) w
      (stack (bed e J (jump K J a) n (tag (decide (t=3)) p)) x) y tree) :
    Runs P (f (atMix t (advice K J a))) w
      (stack (bed e J a n p) x) y (timed (2*Mont.cycle K J) tree) := by
  have high := (jump_good hk sz ho).top
  have fit : padded (2^K) J (jump K J a) := by unfold padded at *;omega
  rw [two_mul,timed_add]
  exact act h t hk sz ho (rotate h _ _ hk hj fit r)

end BitRace.PowerClass.Stretch.Sparse.Descend.Crank
