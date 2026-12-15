import RaceInlineDirect
import RaceCreditMix

/-! 每个素数幂使用独立底数。差值积选定同一个素因子，重复的素数幂只取最小公倍数。 -/
namespace BitRace.OrbitEnd.Multi
open Credit

structure Row where
  q : ℕ
  j : ℕ
  x : ℕ

def Row.size (r : Row) := r.q^(r.j+1)
def dropAt (n : ℕ) (r : Row) := Joint.minus n r.size r.x r.q
def GoodRow (n : ℕ) (r : Row) :=
  r.q.Prime ∧ r.size ∣ n-1 ∧ (r.x:ZMod n)^r.size=1
def mass : List Row → ℕ
  | [] => 1
  | r::rs => Nat.lcm r.size (mass rs)
def delta (n : ℕ) (rs : List Row) := (rs.map (dropAt n)).prod

variable {n p d : ℕ} {r : Row} {rs : List Row} {L : List Packet}

theorem divides (m : ℕ) (all : ∀ r ∈ rs, Row.size r ∣ m) : mass rs ∣ m := by
  induction rs with
  | nil => exact one_dvd _
  | cons r rs ih =>
    exact Nat.lcm_dvd (all r List.mem_cons_self)
      (ih fun a h => all a (List.mem_cons_of_mem _ h))

theorem down (h : r.q.Prime) : r.size/r.q = r.q^r.j := by
  rw [Row.size,pow_succ,Nat.mul_div_cancel _ h.pos]

theorem force (hp : p.Prime) (dv : p ∣ n) (ok : GoodRow n r)
    (nz : ZMod.castHom dv (ZMod p) (dropAt n r) ≠ 0) : r.size ∣ p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom dv (ZMod p)
  have top : f (r.x:ZMod n)^r.size=1 := by rw [←map_pow,ok.2.2,map_one]
  have ne : f (r.x:ZMod n)≠0 := by
    intro z
    have pos := ok.1.pos
    rw [z,zero_pow (by unfold Row.size; positivity)] at top
    exact zero_ne_one top
  rw [dropAt,Joint.minus,down ok.1,map_sub,map_pow,map_one,sub_ne_zero] at nz
  refine dvd_trans ?_ (ZMod.orderOf_dvd_card_sub_one ne)
  apply PlusTrace.Solo.force ok.1 (r:=1) (s:=1)
  · rw [one_mul,pow_one,←pow_succ]
    exact orderOf_dvd_of_pow_eq_one top
  · rw [one_mul]
    exact fun h => nz (orderOf_dvd_iff_pow_eq_one.mp h)

def Common (n : ℕ) (rs : List Row) :=
  ∃ p : ℕ, p.Prime ∧ ∃ dv : p ∣ n,
    ∀ r ∈ rs, ZMod.castHom dv (ZMod p) (dropAt n r)≠0

theorem same (two : 2≤n) (ok : ∀ r ∈ rs, GoodRow n r) :
    delta n rs ≠ 0 ↔ Common n rs := by
  constructor
  · intro ne
    obtain ⟨p,hp,dv,s⟩ := Inline.detect (by omega : 0<n) ne
    refine ⟨p,hp,dv,?_⟩
    intro r m
    have a := ok r m
    have cp := ((Nat.coprime_self_sub_left (by omega : 1≤n)).mpr
      (Nat.coprime_one_left n)).of_dvd_left a.2.1
    exact Inline.leftPass hp s cp a.2.2 (dvd_pow_self _ (Nat.succ_ne_zero _))
      (List.dvd_prod (List.mem_map_of_mem m))
  · rintro ⟨p,hp,dv,test⟩ bad
    have : Fact p.Prime := ⟨hp⟩
    have h := congrArg (ZMod.castHom dv (ZMod p)) bad
    rw [delta,map_list_prod,map_zero,List.prod_eq_zero_iff] at h
    obtain ⟨x,m,z⟩ := List.mem_map.mp h
    obtain ⟨r,t,rfl⟩ := List.mem_map.mp m
    exact test r t z

theorem anchor (two : 2≤n) (big : 1 < mass rs) (ok : ∀ r ∈ rs, GoodRow n r)
    (ne : delta n rs ≠ 0) : Anchor n (mass rs) := by
  obtain ⟨p,hp,dv,t⟩ := (same two ok).mp ne
  exact ⟨big,divides _ fun r m => (ok r m).2.1,p,hp,dv,
    divides _ fun r m => force hp dv (ok r m) (t r m)⟩

def Ready (n d : ℕ) (rs : List Row) (L : List Packet) :=
  2≤n ∧ 0<d ∧ 1 < mass rs ∧ (∀ r ∈ rs, GoodRow n r) ∧ Good n d L ∧
    (∀ a ∈ L, (mass rs).Coprime a.h) ∧ n.size*d ≤ total (seed (mass rs)::L)

theorem sound (ok : Ready n d rs L) (ne : delta n rs ≠ 0) : n.Prime := by
  obtain ⟨two,pos,big,all,good,cp,score⟩ := ok
  exact mixed two pos (anchor two big all ne) good cp score

end BitRace.OrbitEnd.Multi
