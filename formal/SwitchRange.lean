import SwitchCount

/-! Use several weights at once when a merger forces equal residues. -/
namespace SwitchRange
open Coded SwitchLayer SwitchStep SwitchRead SwitchOrbits SwitchCount
set_option maxHeartbeats 2000000

def total (m n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total m n k + if k ≤ n then ways m (n-k) else 0

theorem band {m : Nat} (hm : 0 < m) (n k : Nat) :
    ∃ f : Fin (total m n k) → List Bool,
      Function.Injective f ∧ ∀ i, weight m (f i) ≤ n ∧ n < weight m (f i)+k := by
  induction k with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨f,u,h⟩ := ih
    rw [total]
    by_cases le : k ≤ n
    · rw [ite_eq_left le]
      obtain ⟨g,v,t⟩ := codes hm (n-k)
      refine ⟨fun i => if z : i.val < total m n k then f ⟨i.val,z⟩
        else g ⟨i.val-total m n k,by omega⟩,?_,?_⟩
      · have ne (i j) : f i ≠ g j := by
          have z := h i
          intro eq
          rw [eq,t] at z
          omega
        intro i j eq
        dsimp only at eq
        split at eq <;> split at eq
        · have z := congrArg Fin.val (u eq)
          exact Fin.ext z
        · exact (ne _ _ eq).elim
        · exact (ne _ _ eq.symm).elim
        · have z := congrArg Fin.val (v eq)
          simp only at z
          exact Fin.ext (by omega)
      · intro i
        dsimp only
        split
        · next z => have := h ⟨i.val,z⟩; omega
        · rw [t]; omega
    · rw [ite_eq_right le,Nat.add_zero]
      exact ⟨f,u,fun i => ⟨(h i).1,by have := (h i).2; omega⟩⟩

variable {b : Nat}

def Rigid (hb : 1 < b) (f : Nat → Row b) (k : Nat) : Prop :=
  ∀ u v, Merge hb ((f 0).num hb u) ((f 0).num hb v) →
    weight (f 0).mid.width u % k = weight (f 0).mid.width v % k

theorem many_residues (hb : 1 < b) {f : Nat → Row b} (ok : Good f)
    (pos : 0 < (f 0).mid.width) {D n k : Nat} (room : depth (f 0)+2*n ≤ D)
    (rigid : Rigid hb f k) :
    Many hb D (total (f 0).mid.width n k) := by
  obtain ⟨code,inj,w⟩ := band pos n k
  have h (i) := lengths hb ok (code i) D (by have := (w i).1; omega)
  let time (i) := Classical.choose (h i)
  refine ⟨fun i => iterate hb ((f 0).num hb (code i)) (time i),?_,?_⟩
  · intro i
    exact ⟨suffix hb ok _ _,Classical.choose_spec (h i)⟩
  · rintro i j ⟨t,s,eq⟩
    simp only [← iterate_sum] at eq
    have res := rigid _ _ ⟨_,_,eq⟩
    have same : weight (f 0).mid.width (code i) = weight (f 0).mid.width (code j) := by
      have p := w i
      have q := w j
      generalize weight (f 0).mid.width (code i) = x at p res ⊢
      generalize weight (f 0).mid.width (code j) = y at q res ⊢
      have a := Nat.mod_add_div x k
      have a' := Nat.mod_add_div y k
      rcases Nat.lt_trichotomy (x/k) (y/k) with e|e|e
      · have t := Nat.mul_le_mul_left k e
        rw [Nat.mul_succ] at t
        omega
      · rw [e] at a
        omega
      · have t := Nat.mul_le_mul_left k e
        rw [Nat.mul_succ] at t
        omega
    exact inj (separate_orbits hb ok pos same eq).2

end SwitchRange
