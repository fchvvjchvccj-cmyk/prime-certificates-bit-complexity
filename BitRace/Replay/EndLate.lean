import BitRace.Replay.EndCube

/-! 只从总幂失败推出首投影、所有可停的三幂节点和末次二次检查都不命中。底数 2 先做时，后备抽样字并未执行。 -/

namespace BitRace.ShortOrder.SquarePart.EndSign
variable {n p a q k T v : ℕ} {x : ZMod n}

structure Late (n a T v : ℕ) : Prop where
  first : ¬ sign ((a:ZMod n)^left v T)
  all : ∀ d, d ∣ T → ¬ sign (((a:ZMod n)^left v T)^d)
  terminal : ¬ sixth (((a:ZMod n)^left v T)^(T/3))
  rejects : cube n a T v = false

theorem late (h : Fits n 3 k v) (ho : Odd n) (fail : (a : ZMod n)^(n-1) ≠ 1) :
    Late n a (3^k) v := by
  let y := (a:ZMod n)^left v (3^k)
  have ne : (y^(3^k))^2≠1 := by
    dsimp only [y]
    rw [←pow_mul,←pow_mul,←Nat.mul_assoc,show left v (3^k)*3^k*2=n-1 by
      rw [show left v (3^k)*3^k*2=left v (3^k)*2*3^k by ring]
      unfold left
      rw [← cofactor ho (Odd.pow (by decide : Odd (3:ℕ))) h.eq,h.eq]
      ring]
    exact fail
  have none (d : ℕ) (dv : d ∣ 3^k) : ¬ sign (y^d) := by
    intro ok
    apply ne
    obtain ⟨m,eq⟩ := dv
    rw [eq,pow_mul,← pow_mul (y^d),mul_comm m 2,pow_mul,ok.sq,one_pow]
  have miss : ¬ sixth (y^(3^k/3)) := by
    intro yes
    have endSign := yes.cube
    rw [← pow_mul y _ 3,Nat.div_mul_cancel (split h)] at endSign
    exact ne endSign.sq
  have start : ¬ sign y := by simpa using none 1 (one_dvd _)
  refine ⟨start,none,miss,?_⟩
  change (if sign y then false else decide (sixth (y^(3^k/3)))) = false
  simp [start,miss]

theorem base_two (h : Fits n 3 k v) (ho : Odd n) (fail : (2 : ZMod n)^(n-1) ≠ 1) :
    Late n 2 (3^k) v ∧ route n (3^k) v = .reject ∧ ∀ a, withTwo n a (3^k) v = false := by
  have g := late (a:=2) h ho (by simpa using fail)
  have first := g.first
  have last := g.terminal
  simp only [Nat.cast_ofNat] at first last
  have r : route n (3^k) v = .reject := by simp [route,first,last]
  exact ⟨g,r,fun _ => by simp [withTwo,r]⟩

theorem endpoints (h : Fits n 3 k v) (ho : Odd n) :
    left v (3^k)*(3^k/3)=(n-1)/6 ∧
    3^k/3=3^(k-1) ∧ left v (3^k)*3^k=(n-1)/2 := by
  have eq := cofactor ho (Odd.pow (by decide : Odd (3:ℕ))) h.eq
  have div := Nat.div_mul_cancel (split h)
  have total : left v (3^k)*3^k*2=n-1 := by
    rw [show left v (3^k)*3^k*2=left v (3^k)*2*3^k by ring]
    unfold left
    rw [← eq,h.eq]
    ring
  have small : left v (3^k)*(3^k/3)*6=n-1 := by
    rw [show left v (3^k)*(3^k/3)*6=left v (3^k)*(3^k/3*3)*2 by ring,div,total]
  refine ⟨by omega,?_,by omega⟩
  rcases k with _|l
  · have := split h
    norm_num at this
  rw [pow_succ,Nat.mul_div_cancel _ (by decide),Nat.add_sub_cancel]

end BitRace.ShortOrder.SquarePart.EndSign
