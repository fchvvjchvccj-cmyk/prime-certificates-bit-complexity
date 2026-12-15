import RaceCreditMix

/-! 可执行的双侧证书。负侧一个素数幂，正侧若干严格递增的奇素数。
    不调用 n 的素性判定。所有算术检查仍需独立计费。 -/
namespace BitRace.OrbitEnd.Credit
open PlusTrace

abbrev Item := ℕ × ℕ

def item (n F : ℕ) (i : Item) :=
  let h := i.1
  let a := i.2
  decide (2<h ∧ h ∣ n+1 ∧ F.Coprime h ∧ h.Prime ∧ 2<a ∧ (a-2).Coprime n ∧
    (pair (a:ZMod n) h).1=2)

def entries (I : List Item) := I.map fun i => (⟨i.1,false⟩ : Packet)

def front (n q j x : ℕ) (I : List Item) :=
  decide (2≤n ∧ n%2=1 ∧ q.Prime ∧ q^(j+1) ∣ n-1 ∧
    (x:ZMod n)^(q^j)≠1 ∧ ((x:ZMod n)^(q^j))^q=1 ∧
    I.Pairwise (fun i k => i.1<k.1)) && I.all (item n (q^(j+1)))

def bundle (q j : ℕ) (I : List Item) := seed (q^(j+1)) :: entries I

def verify (n q j x : ℕ) (I : List Item) :=
  front n q j x I && decide (n.size≤total (bundle q j I))

variable {n q j x : ℕ} {I : List Item}

theorem checked (ok : front n q j x I=true) :
    2≤n ∧ Anchor n (q^(j+1)) ∧ Good n 1 (entries I) ∧
      ∀ a ∈ entries I, (q^(j+1)).Coprime a.h := by
  rw [front,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨two,odd,hq,hf,hx,he,ord⟩,all⟩ := ok
  have valid (v : Packet) (hv : v ∈ entries I) :
      Packet.Valid n 1 v ∧ (q^(j+1)).Coprime v.h := by
    obtain ⟨⟨h,a⟩,hi,rfl⟩ := List.mem_map.mp hv
    have ht := all _ hi
    simp only [item,decide_eq_true_eq] at ht
    obtain ⟨big,dv,cp,hp,ha,hc,ht⟩ := ht
    have co := constrain (a:=a) odd hp big dv ⟨ha,hc,ht⟩
    have es : n^(2*1) ≡ 1 [MOD h] := by
      rw [mul_one]
      apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' (by nlinarith : 1≤n^2)).mpr
      have ee : n^2-1=(n+1)*(n-1) := by
        have eq : (n+1)*(n-1)+1=n^2 := by
          nlinarith [congrArg (fun t => (n+1)*t) (Nat.sub_add_cancel (by omega : 1≤n))]
        omega
      rw [ee]
      exact dvd_mul_of_dvd_left dv _
    exact ⟨⟨hp,⟨co,es⟩,by simp⟩,cp⟩
  refine ⟨two,root two hq hf _ hx he,⟨?_,fun a h => (valid a h).1⟩,fun a h => (valid a h).2⟩
  rw [Ordered,entries,List.pairwise_map]
  exact ord

theorem sound (ok : verify n q j x I=true) : n.Prime := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨two,ha,hg,hc⟩ := checked ok.1
  exact mixed two (by decide : 0<1) ha hg hc (by rw [mul_one];exact ok.2)

theorem smallPrice {v : Packet} (hv : 1<v.h) : fee v≤5*v.points := by
  have hs : 0<v.bits := by
    unfold Packet.bits
    have := Nat.lt_size.mpr (show 2^1≤v.h by omega)
    omega
  unfold fee Packet.points
  split <;> omega

theorem totalPrice {L : List Packet} (ok : ∀ v ∈ L, 1<v.h) :
    cost L ≤ 5*total L := by
  induction L with
  | nil => simp [cost,total]
  | cons v L ih =>
    change fee v+cost L≤5*(v.points+total L)
    rw [mul_add]
    exact Nat.add_le_add (smallPrice (ok v List.mem_cons_self))
      (ih (fun a h => ok a (List.mem_cons_of_mem _ h)))

end BitRace.OrbitEnd.Credit
