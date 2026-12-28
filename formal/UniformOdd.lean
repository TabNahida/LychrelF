import UniformSubtract

/-! A disagreement in the middle of an ordinary run can be traced
to the first ordinary row. Its normalized input has odd denominator. -/
namespace Cadence.Uniform.Actual
set_option maxHeartbeats 3700000
variable {g d j s n : Nat} {H : Rhythm g} {u : Sheet H} {b B : Int}
variable (p : Actual u B d) (r : Actual u b d) (lt : b<B) (same : Fixed H s)

theorem scaleSteps {k t : Nat} (dep : j<d) (i : Nat) (ht : t≤H.s i)
    (start : B-b ∣ (k:Int)*p.delta r j i 0) :
    B-b ∣ (k:Int)*p.delta r j i t := by
  induction t with
  | zero => exact start
  | succ t ih =>
    obtain ⟨z,h⟩ := ih (by omega)
    rw [p.next r dep i ht]
    exact ⟨2*z-k*(u.c (j+1) i t+u.r j i t),by grind⟩

include lt same in
theorem odd (dep : j<d) (i : Nat) :
    ∃ n : Nat, (¬2∣n) ∧ ∀ t, t≤H.s i → B-b ∣ (n:Int)*p.delta r j i t := by
  let F := p.flow r lt same
  obtain ⟨n,den⟩ := denominator F.pos (F.x (j+1))
  have cop := F.unit dep den
  have old : F.Kills j n := F.project dep den.kill
  refine ⟨n,?_,fun t ht => p.scaleSteps r dep i ht ?_⟩
  · intro bad
    have dv := Nat.dvd_gcd bad same.even
    rw [Nat.coprime_iff_gcd_eq_one.mp cop] at dv
    omega
  · have z : B-b ∣ (n:Int)*p.diff r (j+1) i := den.kill i
    have w : B-b ∣ (n:Int)*p.diff r j i := old i
    rw [p.entry r dep i,Int.mul_add,Int.mul_add]
    exact Int.dvd_add (Int.dvd_add z w) (Int.dvd_mul_of_dvd_right (Int.dvd_mul_right ..))

include lt same in
theorem backwards (dep : j<d) (i : Nat) {t : Nat} (ht : t<H.s i)
    (h : p.delta r j i t=B-b) : p.delta r j i 0=B-b := by
  obtain ⟨n,hn,den⟩ := p.odd r lt same dep i
  induction t with
  | zero => exact h
  | succ t ih =>
    apply ih (by omega)
    by_cases agree : u.c (j+1) i t=u.r j i t
    · have t1 := p.next r dep i (show t<H.s i by omega)
      rw [agree,h] at t1
      obtain ⟨w,hw⟩ := den t (by omega)
      have e : (n:Int) = 2*(w-n*u.r j i t) := by
        apply Int.eq_of_mul_eq_mul_left (show B-b≠0 by omega)
        have a := congrArg (fun x : Int => (n:Int)*x) t1
        grind
      omega
    · exact p.point r dep (by omega) agree

theorem forwards (dep : j<d) (i : Nat) (entry : p.delta r j i 0=B-b) :
    B-b ∣ p.diff r (j+1) (i+1) := by
  have h := p.scaleSteps r (k:=1) dep i (Nat.le_refl _) (by
    rw [entry,Int.natCast_one,Int.one_mul]; exact Int.dvd_refl _)
  rw [Int.natCast_one,Int.one_mul,p.exit r dep i] at h
  have z := Int.dvd_sub h (Int.dvd_mul_right (B-b) (u.f j (i+1)))
  rwa [Int.add_sub_cancel] at z

include lt same in
theorem ordinaryPoint (dep : j<d) (i : Nat) (bad : low u (j+1) i≠high u j i) :
    p.diff r (j+1) i+p.diff r j i+(B-b)*(u.f j i-u.e (j+1) i)=B-b ∧
      B-b ∣ p.diff r (j+1) (i+1) := by
  have neq : ∃ t, t<H.s i ∧ u.c (j+1) i t≠u.r j i t := by
    apply Classical.byContradiction
    intro no
    apply bad
    have matchBits (t : Nat) (h : t<H.s i) : u.c (j+1) i t=u.r j i t :=
      Classical.byContradiction (fun k => no ⟨t,h,k⟩)
    have e (k : Nat) (h : k≤H.s i) : digits (u.c (j+1) i) k=digits (u.r j i) k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [digits,digits,ih (by omega),matchBits k h]
    exact e _ (Nat.le_refl _)
  obtain ⟨t,h,k⟩ := neq
  have e := p.backwards r lt same dep i h (p.point r dep h k)
  rw [←p.entry r dep i]
  exact ⟨e,p.forwards r dep i e⟩

end Cadence.Uniform.Actual
