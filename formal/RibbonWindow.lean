import RibbonBuild

/-! How many aligned positions suffice? We compare a strip with its
translate by a common period. If the carries differ, all digits on at
least one parity must agree. A short periodicity lemma controls that case. -/
namespace Ribbon.Window
open Overlap
set_option maxHeartbeats 5000000

variable {X Y : Word} {u v b w n m : Nat}

theorem congruent (h : Period X u) (i k : Nat) : X (i+u*k) = X i := by
  rw [← periodic_mod h (i+u*k),Nat.add_mul_mod_self_left,periodic_mod h]

/-- Fine–Wilf for coprime periods. At index u-1 the induction resets
to the chosen starting value, saving the final equality. -/
theorem common (hu : 0<u) (cop : Nat.Coprime u v) (p : Period X u) (q : Period Y v)
    (e : ∀ i, i+1 < u+v → X i=Y i) : FlatWord X := by
  let A := X (u-1+v)
  let P := fun i => X i=A
  have per (i : Nat) : P (i+u) ↔ P i := by unfold P;rw [p]
  have step : Moves P v := by
    intro i h
    let j := i%u
    have hj := Nat.mod_lt i hu
    have a : X j=X i := periodic_mod p i
    have c : X (j+v)=X (i+v) := by
      rw [←periodic_mod p (j+v),show (j+v)%u=(i+v)%u from Nat.mod_add_mod i u v,
          periodic_mod p]
    unfold P at *
    rw [←c]
    by_cases d : j=u-1
    · rw [d]
    have z : j+1 < u := by unfold j at *;omega
    rw [e (j+v) (by omega),q,e j (by omega) |>.symm,a,h]
  have t := cover hu cop per (u-1+v) rfl step
  exact fun i => (t i).trans (t 0).symm

def span (u : Nat) := if 2 ∣ u then u/2 else u
def sample (r : Nat) (X : Word) : Word := fun i => X (r+2*i)

theorem pos (h : 0<u) : 0<span u := by unfold span;split <;> omega

theorem divides (u : Nat) : span u ∣ u := by
  unfold span;split
  · exact ⟨2,by omega⟩
  exact Nat.dvd_refl u

theorem spaced (r : Nat) (p : Period X u) : Period (sample r X) (span u) := by
  intro i;unfold sample span
  split
  · rw [show r+2*(i+u/2)=r+2*i+u by omega,p]
  rw [show r+2*(i+u)=r+2*i+u+u by omega,p,p]

theorem oddFlat (odd : ¬2 ∣ u) (p : Period X u) {r : Nat}
    (e : FlatWord (sample r X)) : FlatWord X := by
  have cop : Nat.Coprime u 2 := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have := Nat.gcd_pos_of_pos_right u (by decide : 0<2)
    have := Nat.le_of_dvd (by decide : 0<2) (Nat.gcd_dvd_right u 2)
    by_cases h : Nat.gcd u 2=2
    · exact (odd (h ▸ Nat.gcd_dvd_left u 2)).elim
    omega
  let P := fun i => ∃ j, X i=X (r+2*j) ∧ (i%u)=(r+2*j)%u
  have per (i : Nat) : P (i+u) ↔ P i := by unfold P;rw [p,Nat.add_mod_right]
  have step : Moves P 2 := by
    rintro i ⟨j,_,h⟩
    have t : (i+2)%u=(r+2*(j+1))%u := by
      rw [←Nat.mod_add_mod,h,Nat.mod_add_mod,show r+2*(j+1)=r+2*j+2 by omega]
    exact ⟨j+1,by rw [←periodic_mod p (i+2),t,periodic_mod p],t⟩
  have all (i) : X i=sample r X 0 := by
    obtain ⟨j,h,_⟩ := cover (by omega : 0<u) cop per r ⟨0,by simp,by simp⟩ step i
    exact h.trans (e j)
  exact fun i => (all i).trans (all 0).symm

theorem matching (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (p : Period X u) (q : Period Y v) {r : Nat}
    (e : ∀ i, i+1 < span u + span v → X (r+2*i)=Y (r+2*i)) :
    FlatWord X ∨ FlatWord Y := by
  have co := (cop.coprime_dvd_left (divides u)).coprime_dvd_right (divides v)
  by_cases a : 2 ∣ u
  · have f : ¬2 ∣ v := fun h => by
      have := (cop.coprime_dvd_left a).eq_one_of_dvd h;omega
    exact .inr (oddFlat f q (common (pos hv) co.symm (spaced r q) (spaced r p)
      fun i d => (e i (by omega)).symm))
  exact .inl (oddFlat a p (common (pos hu) co (spaced r p) (spaced r q) e))

end Ribbon.Window
