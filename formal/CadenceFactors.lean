import CadenceRotations

/-! Find an odd factor witnessing failure of one divisibility.
Only the elementary common-divisor property of a prime is needed. -/
namespace Cadence.Arithmetic
set_option maxHeartbeats 3000000

def Simple (p : Nat) : Prop :=
  1 < p ∧ ∀ k, k ∣ p → k = 1 ∨ k = p

theorem select {n : Nat} (h : 1 < n) : ∃ p, Simple p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases s : Simple n
    · exact ⟨n,s,Nat.dvd_refl n⟩
    apply Classical.byContradiction
    intro no
    apply s
    refine ⟨h,?_⟩
    intro k div
    have lo := Nat.pos_of_dvd_of_pos div (show 0 < n by omega)
    have hi := Nat.le_of_dvd (show 0 < n by omega) div
    by_cases u : k = 1
    · exact Or.inl u
    by_cases v : k = n
    · exact Or.inr v
    obtain ⟨p,a,b⟩ := ih k (by omega) (by omega)
    exact False.elim (no ⟨p,a,Nat.dvd_trans b div⟩)

theorem strip {p n : Nat} (s : Simple p) (nz : 0 < n) :
    ∃ a b : Nat, n = p^a*b ∧ UnitAt p b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases dv : p ∣ n
    · obtain ⟨k,hk⟩ := dv
      have pk : 0 < k := by
        by_cases bad : k = 0
        · simp [bad] at hk
          omega
        · omega
      have pl := Nat.mul_le_mul_right k (show 2 ≤ p from s.1)
      have lb : k < n := by rw [hk]; omega
      obtain ⟨a,b,eq,u⟩ := ih k lb pk
      refine ⟨a+1,b,?_,u⟩
      rw [hk,eq,Nat.pow_succ]
      ac_rfl
    · have cop : Nat.Coprime p n := by
        rw [Nat.coprime_iff_gcd_eq_one]
        rcases s.2 _ (Nat.gcd_dvd_left p n) with e|e
        · exact e
        · exact False.elim (dv (e ▸ Nat.gcd_dvd_right p n))
      refine ⟨0,n,by simp,?_⟩
      intro y d
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at d
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      exact cop.dvd_of_dvd_mul_right d

theorem detect {D g A : Nat} (pos : 0 < D) (gp : 0 < g) (ap : 0 < A)
    (miss : ¬D ∣ g*A) :
    ∃ p h u v w : Nat, 1 < p ∧ g = p^h*v ∧ UnitAt p v ∧ A = p^u*w ∧ UnitAt p w ∧
      p^(h+(u+1)) ∣ D := by
  let N := g*A
  let G := D.gcd N
  let Q := D/G
  let C := N/G
  have up : 0 < G := Nat.gcd_pos_of_pos_left N pos
  have fQ : Q*G = D := Nat.div_mul_cancel (Nat.gcd_dvd_left D N)
  have fC : C*G = N := Nat.div_mul_cancel (Nat.gcd_dvd_right D N)
  have large : 1 < Q := by
    by_cases q0 : Q = 0
    · rw [q0,Nat.zero_mul] at fQ
      omega
    by_cases q1 : Q = 1
    · rw [q1,Nat.one_mul] at fQ
      apply False.elim
      apply miss
      change D ∣ N
      rw [←fQ]
      exact Nat.gcd_dvd_right _ _
    exact Nat.lt_of_not_ge (fun e => q1 (Nat.le_antisymm e (Nat.pos_of_ne_zero q0)))
  obtain ⟨p,s,pq⟩ := select large
  obtain ⟨h,v,gv,unitv⟩ := strip s gp
  obtain ⟨u,w,aw,unitw⟩ := strip s ap
  refine ⟨p,h,u,v,w,s.1,gv,unitv,aw,unitw,?_⟩
  have cop : Nat.Coprime Q C := Nat.coprime_div_gcd_div_gcd up
  have sub : Nat.Coprime p C := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_one_iff]
    intro d dp dc
    exact (Nat.gcd_eq_one_iff.mp cop.gcd_eq_one) d (Nat.dvd_trans dp pq) dc
  have div : p^(h+u) ∣ C*G := by
    rw [fC,Nat.pow_add]
    unfold N
    rw [gv,aw]
    exact ⟨v*w,by ac_rfl⟩
  have dg : p^(h+u) ∣ G := (sub.pow_left (h+u)).dvd_of_dvd_mul_left div
  rw [←fQ,←Nat.add_assoc,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_dvd_mul pq dg

end Cadence.Arithmetic
