import BitRace.Replay.RootRate

/-! 用输入位数计算整数参数。保留四位装帧余量，搜索只依赖位数。
    这里证明计数宽度，尚未把搜索时间加入机器。 -/

namespace BitRace.ShortOrder.Triples

variable {b h w r D : ℕ}

def depth (b r D : ℕ) :=
  Nat.findGreatest (fun h => (toll b h r+5)*2^h + D < b) b.size

def short (b r D : ℕ) :=
  let h := depth b r D
  toll b h r + D/2^h + 1

theorem parameters (hb : 131072 ≤ b) (hr : r ≤ b.size) (hd : D ≤ (3*b)/4+6) :
    1 ≤ depth b r D ∧ (toll b (depth b r D) r+5)*2^depth b r D + D < b ∧
    b ≤ (toll b b.size r+5)*2^(depth b r D+1)+D := by
  have sz := linear_size (m := 131072) (k := 7200) (j := 18)
    (by decide) (by decide) (by decide) hb
  have one : 1 ≤ b.size := Nat.size_pos.mpr (by omega)
  have first : (toll b 1 r+5)*2^1+D < b := by unfold toll;omega
  have ok : (toll b (depth b r D) r+5)*2^depth b r D + D < b :=
    Nat.findGreatest_spec (P := fun h => (toll b h r+5)*2^h+D < b) one first
  refine ⟨Nat.le_findGreatest (P := fun h => (toll b h r+5)*2^h+D < b) one first,ok,?_⟩
  have up : depth b r D+1 ≤ b.size := by
    apply Nat.lt_size.mpr
    have pos := Nat.mul_le_mul_right (2^depth b r D)
      (show 1 ≤ (toll b (depth b r D) r+5) by omega)
    omega
  have fail : ¬ (toll b (depth b r D+1) r+5)*2^(depth b r D+1)+D < b :=
    Nat.findGreatest_is_greatest (P := fun h => (toll b h r+5)*2^h+D < b)
      (Nat.lt_succ_self _) up
  apply (not_lt.mp fail).trans
  unfold toll
  gcongr

theorem short_room (hb : 131072 ≤ b) (hr : r ≤ b.size) (hd : D ≤ (3*b)/4+6) :
    PowerRoom b (depth b r D) (short b r D) r D := by
  obtain ⟨lo,ok,_⟩ := parameters hb hr hd
  let h := depth b r D
  have two : 2 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0<2) lo
  have div := Nat.div_mul_le_self D (2^h)
  have caps : (short b r D + 4)*2^h < b := by
    apply lt_of_le_of_lt _ ok
    change (toll b h r + D/2^h + 1 + 4)*2^h ≤ (toll b h r+5)*2^h+D
    nlinarith
  refine ⟨le_trans (Nat.mul_le_mul_right _ two) (by rw [mul_comm];exact caps.le),caps,?_⟩
  have := Nat.lt_mul_div_succ D (by omega : 0 < 2^h)
  change toll b h r*2^h + D ≤ (toll b h r+D/2^h+1)*2^h
  nlinarith

theorem logarithmic (hb : 131072 ≤ b) (hr : r ≤ b.size) (hd : D ≤ (3*b)/4+6) :
    short b r D ≤ 24*b.size^2+56*b.size+80 := by
  obtain ⟨_,_,bound⟩ := parameters hb hr hd
  have fit := (short_room hb hr hd).fit
  have pos : 1 ≤ 2^depth b r D := by exact Nat.one_le_two_pow
  have mt : toll b b.size r ≤ 3*b.size^2+7*b.size+2 := by
    unfold toll
    nlinarith [Nat.mul_le_mul_right b.size hr]
  rw [pow_succ] at bound
  have cap := Nat.mul_le_mul_right (2^depth b r D) mt
  rw [add_mul  _ 4] at fit
  rw [add_mul _ 5] at bound
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith only [cap,bound,fit,pos,show 4*D ≤ 3*b+24 by omega]

def rootLimit (b : ℕ) := (2*b+2)/3+4

theorem tiny_example :
    depth 131072 3 (rootLimit 131072) = 7 ∧ short 131072 3 (rootLimit 131072) = 1014 := by
  decide +kernel

end BitRace.ShortOrder.Triples
