import BitRace.Replay.ProjLift
import BitRace.Replay.ProjSound

/-! Two independent rescalings preserve the degree test. -/
namespace BitRace.PowerClass.Degree.Projective
open Polynomial
variable {n h : ℕ} {F : Piece n}

theorem targets [Nontrivial (ZMod n)] (ok : Pass h F) :
    F.left.natDegree+F.right.natDegree=h.totient := by
  have u := ok.1.mul ok.2.1
  have top := scale_monic (cyclotomic.monic h (ZMod n)) u
  rw [← natDegree_mul' u.ne_zero,ok.2.2.1,top.1,natDegree_cyclotomic]

theorem rescale [Nontrivial (ZMod n)] (ok : F.Pass h)
    {a b : ZMod n} (ua : IsUnit a) (ub : IsUnit b) :
    let G : Piece n := ⟨C a * F.left,C b*F.right⟩
    Pass h G ∧ G.left.natDegree = F.left.natDegree ∧
      G.right.natDegree = F.right.natDegree := by
  obtain ⟨p,x⟩ := scale_monic ok.1.1 ua
  obtain ⟨q,y⟩ := scale_monic ok.1.2.1 ub
  dsimp only
  refine ⟨⟨by rwa [x],by rwa [y],?_,by rw [p];exact ok.2⟩,p,q⟩
  rw [x,y,map_mul,← ok.1.2.2]
  ring

theorem pair (hp : n.Prime) (cp : n.Coprime h) (hi : 1<h)
    (many : 2 ≤ Lower.index n h) :
    ∃ G : Piece n, Pass h G ∧ 0 < G.left.natDegree ∧
      G.left.natDegree ≤ G.right.natDegree ∧
      G.right.natDegree ≤ G.left.natDegree + 4*period n h ∧
      Short (bits n G.left.natDegree) G.left ∧ Short (bits n G.right.natDegree) G.right := by
  let : Fact n.Prime := ⟨hp⟩
  obtain ⟨F,ok,low,le,bound⟩ := middle hp cp hi many
  obtain ⟨a,u,left⟩ := scale ok.1.1 low
  obtain ⟨b,v,right⟩ := scale ok.1.2.1 (low.trans_le le)
  obtain ⟨pass,x,y⟩ := rescale ok u v
  refine ⟨⟨C a*F.left,C b*F.right⟩,pass,?_⟩
  dsimp only at x y ⊢
  rw [x,y]
  exact ⟨low,le,bound,left,right⟩

theorem saving (k : ℕ) : bits n k = n.size - n.size/(k+1) := by
  unfold bits
  have r := Nat.mod_add_div n.size (k+1)
  have m := Nat.mod_lt n.size (show 0 < k+1 by omega)
  have le := Nat.div_le_self n.size (k+1)
  have eq : (n.size - n.size/(k+1))*(k+1)+(k+1)*(n.size/(k+1)) = (k+1)*n.size := by
    rw [mul_comm (n.size-_),← mul_add,Nat.sub_add_cancel le]
  apply Nat.div_eq_of_lt_le <;> nlinarith only [eq,r,m,Nat.zero_le (n.size%(k+1))]

end BitRace.PowerClass.Degree.Projective
