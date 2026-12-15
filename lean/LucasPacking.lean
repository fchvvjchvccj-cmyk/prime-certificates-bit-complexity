import LucasHandoff
import LucasStates

/-! 扫描状态上界和任意回程输入的区分下界。两者的作用范围不同。 -/
namespace BitRace.EF.Criterion.LucasPacking

open BitRace.Replay Sweep MulDigit LucasSweep LucasPair LucasBridge
open LucasCache (Slot)
open LucasThin (Thin Stored)
open LucasWatch (Small)
open LucasPhase (Pool Rear)

variable {K : ℕ}

theorem columns (K : ℕ) : Fintype.card (Col K) = 2^bits K := by
  have h : Fintype.card (Col K) = Fintype.card (Fin (bits K) → Bool) :=
    Fintype.card_congr (Equiv.vectorEquivFin Bool (bits K))
  rw [h,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

theorem cores (K : ℕ) : Fintype.card (Core K) = 8*(2^K)^4 := by
  let e : Core K ≃ Bool × Digit K × Digit K × Fin (2*2^K) × Bool × Digit K :=
    { toFun := fun p => (p.fresh,p.part,p.gain,p.carry,p.mark,p.prior)
      invFun := fun ⟨f,x,y,z,m,p⟩ => ⟨f,x,y,z,m,p⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod,Digit,Fintype.card_fin,Fintype.card_bool]
  ring

/-- 压缩门控与清理前缀均不会扩大之前的地址界。 -/
theorem shrink (K H : ℕ) :
    Fintype.card (Slot K H) * (Fintype.card (Digit K)+4) +
      Fintype.card (LucasHandoff.Clean K H) * (4*Fintype.card (PC Unit (bits K))) ≤
    Fintype.card (Slot K H) * (Fintype.card (Core K)+4) +
      Fintype.card (Slot K H) * (4*Fintype.card (PC Unit (bits K))) := by
  obtain ⟨d⟩ := LucasSweep.codec_exists K
  have h : Function.LeftInverse (LucasHandoff.save (H := H) d) (LucasHandoff.expand d) := by
    intro c
    apply Subtype.ext
    simp [LucasHandoff.save,LucasHandoff.expand,Function.comp_def]
  have g : Function.LeftInverse (fun p : Core K => p.part) (boot false) := fun _ => rfl
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Fintype.card_le_of_injective _ g.injective) _))
    (Nat.mul_le_mul_right _ (Fintype.card_le_of_injective _ h.injective))

theorem stages (K : ℕ) :
    Fintype.card (Core K) * Fintype.card (Col K) * Fintype.card (Core K)
      ≤ Fintype.card (LucasPair.State K) := by
  let f : (Core K × Col K) × Core K → LucasPair.State K :=
    fun ⟨⟨p,c⟩,q⟩ => .lag p c (some q)
  have h : Function.Injective f := by
    rintro ⟨⟨p,c⟩,q⟩ ⟨⟨r,b⟩,s⟩ he
    simp [f] at he
    simp [he]
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f h

private theorem rear_bound {C A D U G L : ℕ}
    (hg : A*C*A ≤ G) (hc : 8*(C+1) ≤ A) (hu : U ≤ 3*C^2) (hd : D*A = 4*C^2) :
    8*C*((D*(A*(C+1))+U*A)*L) ≤ 7*((D*G+U*A)*L) := by
  have h : 8*(D*(C+1)+U) ≤ 7*(D*A) := by
    have h' := Nat.mul_le_mul_left D hc
    rw [← mul_assoc,mul_comm D 8,mul_assoc] at h'
    omega
  calc
    _ = (8*(D*(C+1)+U))*(C*A*L) := by ring
    _ ≤ (7*(D*A))*(C*A*L) := Nat.mul_le_mul_right _ h
    _ = 7*(D*(A*C*A)*L) := by ring
    _ ≤ _ := by gcongr; exact (Nat.mul_le_mul_left D hg).trans (Nat.le_add_right _ _)

theorem rear (hk : 5 ≤ K) :
    8*Fintype.card (Col K)*Fintype.card (Rear K) ≤ 7*Fintype.card (Stored K) := by
  unfold Rear Stored
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_option]
  apply rear_bound (stages K)
  · rw [columns,cores,bits,pow_succ,mul_comm 3 K,pow_mul]
    have hb : 32 ≤ 2^K := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hb
    rw [hm]
    nlinarith [Nat.zero_le (m^3),Nat.zero_le (m^4)]
  · rw [columns]
    exact LucasStates.two K
  · rw [cores,columns,bits,pow_succ]
    simp only [Digit,Fintype.card_fin,Fintype.card_bool]
    ring

/-- 即使多放一整列，分阶段扫描状态数也不超过旧版。
    比较扫描载荷，不包含门控、低位装卸和外部后继。 -/
theorem space (hk : 5 ≤ K) :
    Fintype.card (Col K) * Fintype.card (Pool (LucasPhase.two K)) ≤
      Fintype.card (Stored K × Small K) := by
  change Fintype.card (Col K) * Fintype.card (Stored K ⊕ (Rear K × Small K)) ≤ _
  rw [Fintype.card_sum,Fintype.card_prod (Rear K) (Small K),Fintype.card_prod (Stored K) (Small K)]
  have h : 8*Fintype.card (Col K) ≤ Fintype.card (Small K) := by
    rw [columns,bits,show 8=2^3 by decide,← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3+(3*K+1) ≤ 4*K+8)).trans
      (LucasStop.watch_bits K hk).1.le
  nlinarith only [Nat.mul_le_mul_right (Fintype.card (Stored K)) h,
    Nat.mul_le_mul_right (Fintype.card (Small K)) (rear hk)]

theorem four_le_three (hk : 5 ≤ K) :
    Fintype.card (Pool (LucasPhase.two K).extend.extend) ≤
      Fintype.card ((LucasThin.two K).extend.Mem × Small K) := by
  change Fintype.card ((Col K × Col K × Stored K) ⊕ ((Col K × Col K × Rear K) × Small K)) ≤
    Fintype.card ((Col K × Stored K) × Small K)
  have h := space hk
  change Fintype.card (Col K) * Fintype.card (Stored K ⊕ (Rear K × Small K)) ≤ _ at h
  simp only [Fintype.card_sum,Fintype.card_prod] at h ⊢
  nlinarith only [Nat.mul_le_mul_left (Fintype.card (Col K)) h]

/-- 固定回扫入口，对任意三列去程输出，第二列可见部分及第三列均可由回写结果区分。
    这是对通用收尾接口的压力测试，不要求这些前缀来自合法蒙哥马利轨迹。 -/
def distinguish (d : Codec K) (t : Thin K × Col K) :=
  let l := LucasThin.expand d t.1 ++ [t.2]
  (LucasThin.finish d () .pair (.rev (boot false 0) (d (0,0,0,false)),(none,none)) l).2

private theorem decode (d : Codec K) (x p : Digit K) (h : Bool)
    (y n z : Digit K) (m : Bool) :
    distinguish d ((x,p,h),d (y,n,z,m)) =
      [d (x,p,z,h),d (y,n,0,m),d (0,0,0,false)] := by
  simp only [distinguish,LucasThin.expand,LucasThin.finish,Sweep.flip,List.map_cons,List.map_nil,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    walk,LucasBridge.engine,LucasWatch.attach,ruleWith,ite_true,rearWith,flushWith,
    LucasSweep.step,Mont.rev_rev,Equiv.symm_apply_apply,LucasSweep.back,Mont.back,boot,Mont.initial]
  simp [digit]
  exact Fin.ext (Nat.mod_eq_of_lt z.isLt)

theorem separated (d : Codec K) : Function.Injective (distinguish d) := by
  rintro ⟨⟨x,p,h⟩,a⟩ ⟨⟨y,q,m⟩,b⟩ eq
  obtain ⟨⟨u,v,w,r⟩,rfl⟩ := d.surjective a
  obtain ⟨⟨i,j,k,s⟩,rfl⟩ := d.surjective b
  simp only [decode,List.cons.injEq,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at eq
  rcases eq with ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,_,rfl⟩,_⟩
  rfl

theorem minimum {A : Type} [Fintype A] (d : Codec K) (enc : Thin K × Col K → A)
    (dec : A → List (Col K)) (ok : ∀ t, dec (enc t) = distinguish d t) :
    2^(5*K+2) ≤ Fintype.card A := by
  have hinj : Function.Injective enc := by
    intro a b h
    apply separated d
    rw [← ok,← ok,h]
  have h := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_prod,LucasStates.thin_size,columns,← pow_add,bits,
    show 2*K+1+(3*K+1)=5*K+2 by omega] at h
  exact h

theorem limits (L : ℕ) :
    (LucasCache.total 16384 4 9 L ≤ 131072^2/2 ↔ L ≤ 1941) ∧
    (LucasCache.total 16384 4 9 L ≤ 11*131072^2/20 ↔ L ≤ 2135) ∧
    (166318246 + LucasCache.total 16384 4 9 L + 1 ≤ 11453802336 + 49153 ↔ L ≤ 2551) ∧
    (902*LucasSweep.bill 16384 9 ≤ LucasCache.total 16384 4 9 L ↔ 3247 ≤ L) := by
  rcases Nat.even_or_odd L with ⟨m,rfl⟩ | ⟨m,rfl⟩ <;> rw [LucasCache.total_eq]
  all_goals
    norm_num [LucasSweep.bill,cost,bits]
    omega


open LucasStop.Controller (IOState Inner Place)
open LucasWatch (Verdict)
open LucasCache (span)

private theorem reserve (hk : 5 ≤ K) :
    Fintype.card (Pool (LucasPhase.two K).extend.extend) +
      (2^bits K)^2 * Fintype.card (Stored K) ≤
      Fintype.card ((LucasThin.two K).extend.Mem × Small K) := by
  change Fintype.card ((Col K × Col K × Stored K) ⊕ ((Col K × Col K × Rear K) × Small K)) +
    _ ≤ Fintype.card ((Col K × Stored K) × Small K)
  have h : 16*Fintype.card (Col K) ≤ Fintype.card (Small K) := by
    rw [columns,bits,show 16=2^4 by decide,← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4+(3*K+1) ≤ 4*K+8)).trans
      (LucasStop.watch_bits K hk).1.le
  have aux : 2*Fintype.card (Col K)*Fintype.card (Stored K) +
      Fintype.card (Col K)*Fintype.card (Rear K)*Fintype.card (Small K) ≤
      Fintype.card (Stored K)*Fintype.card (Small K) := by
    nlinarith only [Nat.mul_le_mul_right (Fintype.card (Stored K)) h,
      Nat.mul_le_mul_right (Fintype.card (Small K)) (rear hk)]
  rw [← columns]
  simp only [Fintype.card_sum,Fintype.card_prod] at aux ⊢
  linarith only [Nat.mul_le_mul_left (Fintype.card (Col K)) aux]

private theorem storedLower (hk : 5 ≤ K) :
    2048*(2^bits K)^2*Fintype.card (Core K) ≤ Fintype.card (Stored K) := by
  have h : 2048 ≤ Fintype.card (Thin K) := by
    rw [LucasStates.thin_size]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ 2*K+1)
  have hl : 0 < Fintype.card (Look K) := Fintype.card_pos_iff.mpr ⟨(none,none)⟩
  unfold Stored
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_prod]
  apply le_trans _ (Nat.le_mul_of_pos_right _ hl)
  apply le_trans _ (Nat.le_add_right _ _)
  rw [mul_assoc]
  exact Nat.mul_le_mul h (LucasStates.state_size K)

theorem slots (K : ℕ) : Fintype.card (Slot K 4) ≤ 5*(2^bits K)^4 := by
  have a := LucasStates.more (A := Col K) 2
  have b := LucasStates.more (A := Col K) 3
  rw [columns] at a b
  change Fintype.card (Slot K 3) ≤ _ at a
  have hp : 1 ≤ 2^bits K := Nat.one_le_pow _ _ (by decide)
  have h3 : Fintype.card (Slot K 3) ≤ 4*(2^bits K)^3 := by
    nlinarith only [a,Nat.mul_le_mul_left (2^bits K) (LucasStates.two K),
      Nat.one_le_pow 3 (2^bits K) hp]
  nlinarith only [b,Nat.mul_le_mul_left (2^bits K) h3,Nat.one_le_pow 4 (2^bits K) hp]

private theorem overhead {C A I U M P D : ℕ} (hc0 : 1 ≤ C) (ha : 1 ≤ A) (hm : 1 ≤ M) (hp : 1 ≤ P)
    (hi : I ≤ 32*C^4) (hu : U ≤ 5*C^4) (hd : 2048*C^2*A ≤ D) :
    I + 2*2*4*2*I + U*(A+4) + U*(4*P) + 4 ≤ M*(C^2*D*P) := by
  have ha' : C^4 ≤ C^4*A := Nat.le_mul_of_pos_right _ ha
  have hp' : C^4*A ≤ C^4*A*P := Nat.le_mul_of_pos_right _ hp
  have hu' : U*(4*P) ≤ 20*C^4*A*P := by
    nlinarith only [Nat.mul_le_mul_right P hu,Nat.mul_le_mul_right P ha']
  have hc : 1 ≤ C^4 := Nat.one_le_pow 4 C hc0
  apply le_trans _ (Nat.le_mul_of_pos_left _ hm)
  nlinarith only [hi,hu,hu',ha',hp',hc,Nat.mul_le_mul_right A hu,
    Nat.mul_le_mul_right P (Nat.mul_le_mul_left (C^2) hd)]

set_option maxHeartbeats 2000000 in
/-- 计入装卸、门控、局部清理和弹带，即使只和旧三列的扫描地址相比也足够。 -/
theorem full (hk : 5 ≤ K) (S : Type) [Fintype S] :
    Fintype.card (Place (LucasPhase.two K).extend.extend.driver.kernel
      (LucasHandoff.Aux (LucasPhase.two K).extend.extend.driver.kernel S)) ≤
    Fintype.card ((Mode × PC ((LucasThin.two K).extend.Mem × Small K) (bits K)) ⊕ S) := by
  have hp : 1 ≤ Fintype.card (PC Unit (bits K)) := Fintype.card_pos_iff.mpr ⟨.done ()⟩
  have hm : 1 ≤ Fintype.card Mode := Fintype.card_pos_iff.mpr ⟨.pair⟩
  have hc : 1 ≤ 2^bits K := Nat.one_le_pow _ _ (by decide)
  have hi : Fintype.card (Buffer (span K 4)) ≤ 32*(2^bits K)^4 := by
    have h := LucasStates.buf (span K 4)
    rw [show span K 4+1 = bits K*4+5 by unfold span; omega,pow_add,pow_mul] at h
    omega
  have o := overhead hc (hc.trans (LucasStates.core_size K)) hm hp hi (slots K) (storedLower hk)
  have r := Nat.mul_le_mul_left (Fintype.card Mode)
    (Nat.mul_le_mul_right (Fintype.card (PC Unit (bits K))) (reserve hk))
  simp only [LucasStop.Controller.Place,LucasStop.Controller.Inner,IOState,LucasHandoff.Aux,LucasStop.Wash,
    LucasPhase.Plan.driver,LucasPhase.Driver.kernel,
    LucasStates.pc (A := Pool (LucasPhase.two K).extend.extend),
    LucasStates.pc (A := (LucasThin.two K).extend.Mem × Small K),
    Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    show Fintype.card Verdict = 4 by simp [Verdict]] at o r ⊢
  linarith only [o,r,shrink K 4]

end BitRace.EF.Criterion.LucasPacking
