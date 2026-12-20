import DecimalTape

/-! Endpoint potential and its equality case. -/
namespace FourPhase.Tape
variable (r : Tape) (t : Int) {g p : Nat}

def level (q : Nat) : Nat :=
  if 16 ≤ q then 4 else if 8 ≤ q then 3 else if 4 ≤ q then 2 else if 2 ≤ q then 1 else 0

def height (t : Int) := level (r.outer t)

theorem endpoint :
    1 + r.height t ≤ 4*r.bit t + r.height (t+1) ∧
    (1 + r.height t = 4*r.bit t + r.height (t+1) → r.height t < 4) := by
  have v := r.low t 0
  have w := r.high t 0
  have a := r.bits t 0
  have b := r.bits t 1
  have u := r.digits t 0
  have l := r.digits (t+1) 0
  have pos := r.first t
  unfold height outer bit level
  by_cases h : r.h t 0 = 0
  · rw [h] at w ⊢
    simp only [Nat.zero_add] at w v
    repeat' first | omega | split
  · have h₁ : r.h t 0 = 1 := by omega
    have := r.inserted t h₁
    have := r.digits (t+1) (0+r.h t 0)
    repeat' first | omega | split

theorem telescope (n : Nat) :
    n + r.height t ≤ 4*r.growth t n + r.height (t+n) := by
  induction n generalizing t with
  | zero => simp [growth]
  | succ n ih =>
    have a := r.endpoint t
    have b := ih (t+1)
    rw [growth, show t+↑(n+1 : Nat) = t+1+(n : Int) by omega]
    omega

theorem height_period (z : r.Cycle p g) : r.height (t+p) = r.height t := by
  simp only [height,outer,z.low t,z.high t]

theorem lower_growth (z : r.Cycle p g) : p ≤ 4*g := by
  have v := r.telescope 0 p
  rw [r.height_period 0 z,z.change] at v
  omega

theorem tight (z : r.Cycle (4*g) g) :
    1 + r.height t = 4*r.bit t + r.height (t+1) ∧ r.height t < 4 := by
  have full := z.change t
  have same := r.height_period t z
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt z.pos)
  rw [e,growth] at full
  have bound := r.telescope (t+1) n
  rw [show t+1+(n:Int) = t+↑(4*g : Nat) by omega,same] at bound
  have a := r.endpoint t
  have eq : 1 + r.height t = 4*r.bit t + r.height (t+1) := by omega
  exact ⟨eq,a.2 eq⟩

theorem phase (z : r.Cycle (4*g) g) :
    r.height (t+4) = r.height t ∧
    (r.height t = 0 → r.bit t = 0 ∧ r.bit (t+1) = 0 ∧ r.bit (t+2) = 0 ∧ r.bit (t+3) = 1) := by
  have h := r.tight t z
  have a := r.tight (t+1) z
  have b := r.tight (t+2) z
  have c := r.tight (t+3) z
  have d := r.tight (t+4) z
  rw [show t+1+1 = t+2 by omega] at a
  rw [show t+2+1 = t+3 by omega] at b
  rw [show t+3+1 = t+4 by omega] at c
  omega

theorem origin (z : r.Cycle (4*g) g) : ∃ s : Int, r.height s = 0 := by
  have h := r.tight 0 z
  have a := r.tight 1 z
  have b := r.tight 2 z
  have c := r.tight 3 z
  change 1 + r.height 0 = 4*r.bit 0 + r.height 1 ∧ _ at h
  change 1 + r.height 1 = 4*r.bit 1 + r.height 2 ∧ _ at a
  change 1 + r.height 2 = 4*r.bit 2 + r.height 3 ∧ _ at b
  have cases : r.height 0 = 0 ∨ r.height 1 = 0 ∨ r.height 2 = 0 ∨ r.height 3 = 0 := by omega
  rcases cases with e|e|e|e
  · exact ⟨_,e⟩
  · exact ⟨_,e⟩
  · exact ⟨_,e⟩
  · exact ⟨_,e⟩

theorem shifts {f : Int → Nat} (s : Int) (step : ∀ u, f (u+4) = f u) (k : Int) :
    f (s+4*k) = f s := by
  have forward (a : Int) (n : Nat) : f (a+4*n) = f a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show a+4*↑(n+1:Nat) = (a+4*(n:Int))+4 by omega,step,ih]
  by_cases pos : 0 ≤ k
  · simpa [Int.toNat_of_nonneg pos] using forward s k.toNat
  · have h := forward (s+4*k) (-k).toNat
    rw [show s+4*k+4*↑(-k).toNat = s by omega] at h
    exact h.symm

theorem gaps (z : r.Cycle (4*g) g) (e : r.height t = 0) (k : Int) :
    let s := t+4*k
    r.bit s = 0 ∧ r.bit (s+1) = 0 ∧ r.bit (s+2) = 0 ∧ r.bit (s+3) = 1 := by
  exact (r.phase (t+4*k) z).2 ((shifts (f:=r.height) t (fun u => (r.phase u z).1) k).trans e)

#print axioms FourPhase.Tape.lower_growth
#print axioms FourPhase.Tape.gaps
end FourPhase.Tape
