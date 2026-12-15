import RaceStreamOrbit

/-! 对乘积商 k 逐一检查小模数下两因子的和、积是否相容。
    当宽度已足够时，取 r=0 即可，不调用任何小表。 -/
namespace BitRace.OrbitEnd
open Finset

variable {n m r w s : ℕ} {S : Finset ℕ}

def possible (m n s : ℕ) : Bool :=
  (List.range m).any fun x => (List.range m).any fun y =>
    decide ((x*y)%m=n%m ∧ (x+y)%m=s%m)

theorem existsPair {x y : ℕ} (hm : 0 < m) (e : n=x*y) (hs : s=x+y) :
    possible m n s=true := by
  rw [possible,List.any_eq_true]
  refine ⟨x%m,List.mem_range.mpr (Nat.mod_lt _ hm),List.any_eq_true.mpr
    ⟨y%m,List.mem_range.mpr (Nat.mod_lt _ hm),decide_eq_true ?_⟩⟩
  rw [e,hs]
  exact ⟨(Nat.mul_mod x y m).symm,(Nat.add_mod x y m).symm⟩

def check (m r n w : ℕ) : Bool :=
  decide (2≤n ∧ 0 < m ∧ n+1<(r+1)*w+4) &&
    (List.range r).all fun j => !possible m n (n+1-(j+1)*w)

theorem terminal (ok : ∀ h ∈ S, Local n h) (pass : check m r n (width n S)=true) :
    n.Prime := by
  obtain ⟨⟨two,hm,wide⟩,all⟩ := (show (2≤n ∧ 0 < m ∧ n+1<(r+1)*width n S+4) ∧
    ∀ j ∈ List.range r, (!possible m n (n+1-(j+1)*width n S))=true by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using pass)
  by_contra bad
  obtain ⟨p,q,k,hp,hq,hk,e,he⟩ := obstruction two ok bad
  have hkr : k≤r := by
    by_contra! h
    have := Nat.mul_le_mul_right (width n S) (show r+1≤k by omega)
    omega
  have hd := all (k-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hk,existsPair hm e (by omega : n+1-k*width n S=p+q)] at hd
  contradiction

theorem direct (two : 2≤n) (ok : ∀ h ∈ S, Local n h) (wide : n≤width n S) : n.Prime := by
  apply terminal (m:=1) (r:=0) ok
  simp [check,two]
  omega

theorem combine {U V : Finset ℕ} (n : ℕ) :
    width n (U ∪ V)=Nat.lcm (width n U) (width n V) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro h hh
    rcases mem_union.mp hh with h₁|h₂
    · exact (dvd_lcm (f:=weight n) h₁).trans (Nat.dvd_lcm_left _ _)
    · exact (dvd_lcm (f:=weight n) h₂).trans (Nat.dvd_lcm_right _ _)
  apply Nat.lcm_dvd
  · exact Finset.lcm_dvd fun _ hh => dvd_lcm (mem_union_left _ hh)
  · exact Finset.lcm_dvd fun _ hh => dvd_lcm (mem_union_right _ hh)

def Hit (n : ℕ) := ∃ (S : Finset ℕ) (m r : ℕ),
  (∀ h ∈ S, Local n h) ∧ check m r n (width n S)=true

theorem sound (h : Hit n) : n.Prime := by
  obtain ⟨_,_,_,ok,pass⟩ := h
  exact terminal ok pass

end BitRace.OrbitEnd
