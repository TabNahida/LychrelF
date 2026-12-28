import CadencePrimitive

/-! Periods and common denominators using integer congruences.
All offsets are scaled by the same positive integer m. -/
namespace Cadence.Uniform
set_option maxHeartbeats 2300000

def Cong (m x y : Int) := m ∣ x-y
variable {m x y z w : Int}

namespace Cong

theorem id (m x : Int) : Cong m x x := by simp [Cong]
theorem of_eq (h : x=y) : Cong m x y := by rw [h]; exact id _ _
theorem eq (h : Cong m x y) : x % m = y % m :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp h)
theorem flip (h : Cong m x y) : Cong m y x := by
  obtain ⟨a,h⟩ := h
  exact ⟨-a,by grind⟩
theorem trans (h : Cong m x y) (k : Cong m y z) : Cong m x z := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a+b,by grind⟩
theorem zero (h : Cong m x 0) : m ∣ x := by simpa [Cong] using h
theorem vanish (h : m ∣ x) : Cong m x 0 := by simpa [Cong]
theorem scale (a : Int) (h : Cong m x y) : Cong m (a*x) (a*y) := by
  unfold Cong
  rw [← Int.mul_sub]
  exact Int.dvd_mul_of_dvd_right h
theorem right (h : Cong m x y) (a : Int) : Cong m (x*a) (y*a) := by
  rw [Int.mul_comm x,Int.mul_comm y]
  exact h.scale _
theorem add (h : Cong m x y) (k : Cong m z w) : Cong m (x+z) (y+w) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a+b,by grind⟩
theorem sub (h : Cong m x y) (k : Cong m z w) : Cong m (x-z) (y-w) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a-b,by grind⟩
theorem adjust (h : Cong m x y) (hx : x=z) (hy : y=w) : Cong m z w := hx ▸ hy ▸ h
theorem same (h : Cong m x y) (k : m ∣ x) : m ∣ y := (h.flip.trans (.vanish k)).zero
theorem pass (h : Cong m x y) (k : m ∣ y) : m ∣ x := (h.trans (.vanish k)).zero
end Cong

/-- A least positive index without requiring an executable decision procedure. -/
structure First (f : Nat → Prop) (n : Nat) : Prop where
  pos : 0 < n
  hit : f n
  least : ∀ k, 0 < k → f k → n ≤ k

theorem first {f : Nat → Prop} {n : Nat} (pos : 0 < n) (hit : f n) :
    ∃ k, First f k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i, 0 < i ∧ i < n ∧ f i
    · obtain ⟨i,p,u,v⟩ := h
      exact ih i u p v
    · exact ⟨n,pos,hit,fun i p v => Nat.le_of_not_gt (fun u => h ⟨i,p,u,v⟩)⟩

/-- A common reduced denominator of a family of scaled rational numbers. -/
structure Den (m : Int) (f : Nat → Int) (n : Nat) : Prop where
  pos : 0 < n
  kill : ∀ i, m ∣ (n:Int)*f i
  least : ∀ r : Nat, (∀ i, m ∣ (r:Int)*f i) → n ∣ r

theorem denominator (hm : 0 < m) (f : Nat → Int) : ∃ n, Den m f n := by
  let p (n : Nat) := ∀ i, m ∣ (n:Int)*f i
  have ha : p m.toNat := by
    intro i
    rw [Int.toNat_of_nonneg (by omega)]
    exact Int.dvd_mul_right ..
  obtain ⟨n,h⟩ := first (f:=p) (by omega : 0 < m.toNat) ha
  refine ⟨n,h.pos,h.hit,?_⟩
  intro r hr
  have hmod : p (r%n) := by
    intro i
    have e : (r:Int) = ↑(r%n)+(r/n:Nat)*(n:Int) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact (Nat.mod_add_div r n).symm :
        r = r%n + r/n*n)
    have h1 := hr i
    have h2 := h.hit i
    obtain ⟨a,v⟩ := h1
    obtain ⟨b,u⟩ := h2
    exact ⟨a-(r/n:Nat)*b,by grind⟩
  apply Nat.dvd_of_mod_eq_zero
  have := Nat.mod_lt r h.pos
  by_cases hp : 0 < r%n
  · have := h.least _ hp hmod
    omega
  · omega

def Order (m v : Int) (n : Nat) := Den m (fun _ => v) n

namespace Order
variable {n : Nat} (h : Order m x n)
include h
theorem positive : 0 < n := Den.pos h
theorem kill : m ∣ (n:Int)*x := Den.kill h 0
theorem divides {r : Nat} (u : m ∣ (r:Int)*x) : n ∣ r := Den.least h r (fun _ => u)
theorem congruent (u : Cong m x y) : Order m y n :=
  ⟨h.positive,fun _ => (u.scale n).same h.kill,fun r hr => h.divides ((u.scale r).pass (hr 0))⟩
end Order

end Cadence.Uniform
