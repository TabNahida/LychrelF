import UniformFlow

/-! A factor newly detected in one layer persists in every later
denominator ratio when it is coprime to the time period. -/
namespace Cadence.Uniform.Flow
set_option maxHeartbeats 3000000
variable {a d j g r t p n b : Nat} {m : Int} (F : Flow a g d m)

def Gain (j p : Nat) : Prop :=
  ∃ r : Nat, F.Kills j r ∧ ∀ n : Nat, F.Kills (j+1) (n*r) → p ∣ n

theorem absorb (h : F.Kills j r) {n : Nat} (dvd : r ∣ n) : F.Kills j n := by
  obtain ⟨w,hv⟩ := dvd
  intro i
  rw [hv,Int.natCast_mul,Int.mul_comm (r:Int),Int.mul_assoc]
  exact Int.dvd_mul_of_dvd_right (h _)

theorem ratio (depth : j < d) (h : F.Gain j p) (den : Den m (F.x j) r)
    (kill : F.Kills (j+1) n) : r*p ∣ n := by
  obtain ⟨u,hu,force⟩ := h
  obtain ⟨v,hv⟩ := den.least _ (F.project depth kill)
  have div : n ∣ v*u := by
    obtain ⟨z,hz⟩ := den.least u hu
    exact ⟨z,by rw [hv,hz]; ac_rfl⟩
  obtain ⟨w,hw⟩ := force v (F.absorb kill div)
  exact ⟨w,by rw [hv,hw]; ac_rfl⟩

theorem nonzero (depth : j < d) (h : F.Gain j p) (pp : 1<p) (i : Nat) :
    ¬ m ∣ F.x (j+1) i := by
  intro bad
  obtain ⟨v,hit,force⟩ := h
  have all (l : Nat) : m ∣ (v:Int)*F.x (j+1) (i+l) :=
    (F.advance0 depth v i hit l).pass (Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right bad))
  have q := force 1 (by
    intro k
    rw [Nat.one_mul]
    have roll (u : Nat) : F.x (j+1) (k+g*u) = F.x (j+1) k := by
      induction u with
      | zero => simp
      | succ u ih => rw [Nat.mul_succ,← Nat.add_assoc,F.cyclic _ _ depth,ih]
    have hi := Nat.mul_le_mul_right i F.groups
    have e : i ≤ k+g*i := by omega
    rw [← roll i,← Nat.add_sub_of_le e]
    exact all _)
  have := Nat.dvd_one.mp q
  omega

theorem raise (depth : j+1 < d) (h : F.Gain j p) (period : F.Turn (j+2) t)
    (pa : p.Coprime a) (pt : p.Coprime t) : F.Gain (j+1) p := by
  obtain ⟨u,hu,force⟩ := h
  refine ⟨span a t*u, F.consume (by omega) (fun h i hz => period h i (by omega)) hu, ?_⟩
  intro n hit
  apply (pt.mul_right (pa.pow_right t)).dvd_of_dvd_mul_right
  apply force
  intro i
  have k := F.fold depth period (i:=i)
    (F.advance0 (j:=j) (by omega) u i hu)
  have s := hit i
  rw [Int.natCast_mul,Int.natCast_mul] at s
  have y := (k.scale n).same (by rw [← Int.mul_assoc]; exact s)
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.natCast_pow]
  obtain ⟨w,e⟩ := y
  exact ⟨-w,by grind⟩

theorem propagate {k : Nat} (depth : j < d) (le : k ≤ j)
    (h : F.Gain k p) (period : F.Turn (j+1) t)
    (pa : p.Coprime a) (pt : p.Coprime t) : F.Gain j p := by
  induction j with
  | zero =>
    have : k=0 := by omega
    rw [←this]
    exact h
  | succ j ih =>
    by_cases he : k=j+1
    · rw [←he]; exact h
    · apply F.raise depth _ period pa pt
      exact ih (by omega) (by omega) (fun h i hz => period h i (by omega))

theorem beginOne : F.Gain 0 (a-1) := by
  refine ⟨1,by intro i; simp [F.empty],?_⟩
  intro n hn
  have h := hn 0
  rw [Nat.mul_one] at h
  have nz : F.x 1 0 ≠ 0 := by
    intro e
    have q := F.first 0
    rw [e,Int.mul_zero] at q
    exact (Int.ne_of_gt F.pos) q.symm
  obtain ⟨w,hw⟩ := h
  rw [←Int.natCast_dvd_natCast,Int.natCast_sub (by have := F.large; omega)]
  refine ⟨w,?_⟩
  apply Int.eq_of_mul_eq_mul_right nz
  rw [hw]
  have := F.first 0
  simp only [Int.natCast_one]
  grind

theorem constant (depth : j < d) (h : F.Turn (j+1) 1) : F.Gain j (a-1) := by
  have u := spanUnit F.base (show 0<1 by decide)
  simp only [span,Nat.pow_one] at u
  exact F.propagate depth (Nat.zero_le _) F.beginOne h u (by simp [Nat.coprime_iff_gcd_eq_one])

/-- Detect a new factor by one non-repeating difference. -/
theorem beginChange {u : Nat} (turn : F.Turn j t) (i : Nat)
    (ord : Order m (F.x (j+1) (i+t) - F.x (j+1) i) u)
    (dvd : p ∣ u) (pt : p.Coprime (span a t)) (depth : j < d) : F.Gain j p := by
  refine ⟨(span a t)^j,F.length (by omega) turn,?_⟩
  intro n hit
  apply (pt.pow_right j).dvd_of_dvd_mul_right
  apply Nat.dvd_trans dvd
  apply ord.divides
  rw [Int.mul_sub]
  exact Int.dvd_sub (hit _) (hit _)

end Cadence.Uniform.Flow
