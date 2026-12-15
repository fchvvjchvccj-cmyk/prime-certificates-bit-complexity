import MultiRows
import MultiDensity
import RaceJointSeeds

/-! 生成器对每个不同素因子独立选择两个公共底数中的一个。目标幂和合并后的最小公倍数保持不变。 -/
namespace BitRace.OrbitEnd.Multi
open Finset Credit
variable {n g h : ℕ} {r : Row} {rs : List Row}

def Valid (n : ℕ) (r : Row) := r.q.Prime ∧ r.size ∣ n-1
def keys (rs : List Row) := (rs.map Row.q).toFinset
def choose (n q g h : ℕ) :=
  if Joint.power (g:ZMod n) ((n-1)/q)=1 then h else g
def issue (n g h : ℕ) (r : Row) :=
  { r with x := Joint.genX n r.size (choose n r.q g h) }

theorem unchanged (n g h : ℕ) (rs : List Row) :
    mass (rs.map (issue n g h))=mass rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons,mass,mass,ih];rfl

theorem pick (m : (g,h) ∈ good n (keys rs)) (t : r ∈ rs) :
    choose n r.q g h ∈ seeds n ∧
    (choose n r.q g h:ZMod n)^((n-1)/r.q) ≠ 1 := by
  obtain ⟨inPair,no⟩ := mem_sdiff.mp m
  obtain ⟨hg,hh⟩ := mem_product.mp inPair
  rw [choose,Joint.powerEq]
  split
  next e =>
    refine ⟨hh,fun z => no (mem_biUnion.mpr ⟨r.q,?_,?_⟩)⟩
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem t)
    · exact mem_product.mpr ⟨mem_filter.mpr ⟨hg,e⟩,mem_filter.mpr ⟨hh,z⟩⟩
  next e => exact ⟨hg,e⟩

theorem liftRow (hp : n.Prime) (ok : Valid n r) (t : r ∈ rs)
    (m : (g,h) ∈ good n (keys rs)) :
    GoodRow n (issue n g h r) ∧ dropAt n (issue n g h r) ≠ 0 := by
  have : Fact n.Prime := ⟨hp⟩
  let a := choose n r.q g h
  obtain ⟨s,ne⟩ := pick m t
  obtain ⟨lo,hi⟩ := mem_Ico.mp s
  have nz : (a:ZMod n) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt lo hi
  have x : ((issue n g h r).x:ZMod n) = (a:ZMod n)^((n-1)/r.size) := by
    simp [issue,Joint.genX,Joint.powerEq,a]
  have e : (n-1)/r.size * (r.size/r.q) = (n-1)/r.q := by
    rw [←Nat.mul_div_assoc _ (show r.q ∣ r.size from dvd_pow_self _ (Nat.succ_ne_zero _)),
      Nat.div_mul_cancel ok.2]
  refine ⟨⟨ok.1,ok.2,?_⟩,?_⟩
  · rw [x,←pow_mul]
    change (a:ZMod n)^((n-1)/r.size*r.size)=1
    rw [Nat.div_mul_cancel ok.2,ZMod.pow_card_sub_one_eq_one nz]
  rw [dropAt,Joint.minus,x,sub_ne_zero,←pow_mul]
  change (a:ZMod n)^((n-1)/r.size*(r.size/r.q)) ≠ 1
  rw [e]
  exact ne

theorem issued (hp : n.Prime) (all : ∀ r ∈ rs, Valid n r)
    (m : (g,h) ∈ good n (keys rs)) :
    (∀ r ∈ rs.map (issue n g h), GoodRow n r) ∧ delta n (rs.map (issue n g h))≠0 := by
  have : Fact n.Prime := ⟨hp⟩
  constructor
  · intro u hu
    obtain ⟨r,t,rfl⟩ := List.mem_map.mp hu
    exact (liftRow hp (all r t) t m).1
  · rw [delta,Ne,List.prod_eq_zero_iff]
    intro z
    obtain ⟨u,v,e⟩ := List.mem_map.mp z
    obtain ⟨r,t,rfl⟩ := List.mem_map.mp v
    exact (liftRow hp (all r t) t m).2 e

theorem dense (hp : n.Prime) (all : ∀ r ∈ rs, Valid n r) :
    (n-1)^2 < 2*(good n (keys rs)).card := by
  apply majority hp
  intro q m
  obtain ⟨r,t,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  exact ⟨(all r t).1,(dvd_pow_self _ (Nat.succ_ne_zero _)).trans (all r t).2⟩

end BitRace.OrbitEnd.Multi
