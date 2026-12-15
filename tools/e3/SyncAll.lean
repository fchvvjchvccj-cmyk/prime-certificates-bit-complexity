import tools.e3.SyncCount
namespace BitRace.Sync
open Signed Probe Joint Finset
variable {n j k T : ℕ} {S : Finset ℕ} {v h : ℕ → ℕ}

/-- 一个最终迹字段在每个真实素因子上同时给出全部阶标签。 -/
theorem every (odd : Odd n) (four : 4 ∣ 2^j) (fullP : 2^j ∣ 4*k)
    (co : (4*k).Coprime n) (ne : S.Nonempty)
    (pr : ∀ r ∈ S, Nat.Prime r) (ro : ∀ r ∈ S, Odd r)
    (idx : ∀ r ∈ S, h r * r=k) (power : ∀ r ∈ S, r^v r ∣ 4*k)
    (top : D (T:ZMod n) k=0)
    (unit : IsUnit (∏ r ∈ S, (2-D (T:ZMod n) (h r*4)))) :
    ∀ q : ℕ, q.Prime → q ∣ n → Side (2^j*(∏ r ∈ S, r^v r)) q := by
  intro q pq dv
  let : Fact q.Prime := ⟨pq⟩
  have oq := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr odd).of_dvd_right dv)
  let Z := if 4 ∣ q-1 then q-1 else q+1
  have hit := congrArg (ZMod.castHom dv (ZMod q)) top
  rw [traceMap,map_natCast,map_zero] at hit
  have all := (unit.map (ZMod.castHom dv (ZMod q))).ne_zero
  rw [map_prod] at all
  have data (r : ℕ) (hr : r ∈ S) : 2^j ∣ Z ∧ r^v r ∣ Z := by
    have good := (Finset.prod_ne_zero_iff.mp all) r hr
    rw [map_sub,map_ofNat,traceMap,map_natCast,← compose] at good
    have nz : D (T:ZMod q) (h r)≠0 := by
      intro z
      rw [z] at good
      apply good
      norm_num [D]
    have dr : r ∣ 4*k := by
      rw [← idx r hr]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    obtain ⟨o,od,b,m,side0⟩ := localOrder pq oq (ro r hr)
      ((co.of_dvd_left dr).of_dvd_right dv) (by rwa [idx r hr]) (by rwa [idx r hr]) nz
    have div := align pq.one_lt.le four b side0
    rw [idx r hr] at od
    have no : ¬o ∣ 4*k/r := by
      rwa [← idx r hr,← mul_assoc,Nat.mul_div_cancel _ (pr r hr).pos]
    exact ⟨b.trans div,(liftOrder (pr r hr) od no dr _ (power r hr)).trans div⟩
  obtain ⟨r,hr⟩ := ne
  have cop : (2^j).Coprime (∏ r ∈ S, r^v r) :=
    Nat.Coprime.prod_right fun i hi => (Nat.coprime_two_left.mpr (ro i hi)).pow _ _
  have dz := cop.mul_dvd_of_dvd_of_dvd (data r hr).1
    (collect (v:=v) pr (fun i hi => (data i hi).2))
  apply side pq.one_lt.le
  unfold Z at dz
  split at dz
  · exact Or.inl dz
  exact Or.inr dz

theorem single (big : 1<n) (odd : Odd n) (four : 4 ∣ 2^j) (fullP : 2^j ∣ 4*k)
    (co : (4*k).Coprime n) (ne : S.Nonempty)
    (pr : ∀ r ∈ S, Nat.Prime r) (ro : ∀ r ∈ S, Odd r)
    (idx : ∀ r ∈ S, h r * r=k) (power : ∀ r ∈ S, r^v r ∣ 4*k)
    (top : D (T:ZMod n) k=0)
    (unit : IsUnit (∏ r ∈ S, (2-D (T:ZMod n) (h r*4))))
    (cl : Clear (2^j*(∏ r ∈ S, r^v r)) n) : n.Prime :=
  Sync.sound big (every odd four fullP co ne pr ro idx power top unit) cl

end BitRace.Sync
