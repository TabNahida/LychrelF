import EarlyBurst

/-!
The four-term sum of a binary word is binary precisely when its
ones are separated by at least four places. The ninth output on the
extremal trace is that four-term sum.
-/
namespace FourPhase.Early
open Orbit Prefix

def tri (f : Seq) : Seq := fun j => f j + delay f j + delay (delay f) j
def quad (f : Seq) : Seq := fun j => f j + delay (tri f) j

def Wide (f : Seq) := Bits (quad f)

theorem local_wide {f : Seq} (w : Wide f) (j : Nat) :
    f j + delay f j + delay (delay f) j + delay (delay (delay f)) j ≤ 1 := by
  have u := w j
  cases j <;> simp only [quad,tri,delay] at u ⊢ <;> omega

theorem simple_wide {f : Seq} (w : Wide f) : Bits f ∧ Bits (adj f) :=
  ⟨fun j => by have := local_wide w j; omega,
   fun j => by have := local_wide w j; unfold adj; omega⟩

theorem partition {f : Seq} (w : Wide f) :
    carry2 f = delay f ∧ rem2 f = fun j => f j + delay (delay f) j := by
  constructor <;> funext j <;> have a := local_wide w j
  · rw [carry2,prev]; omega
  · rw [rem2,prev]; omega

variable {n : Nat}

theorem necessary (p : 0 < n) (h : Four n) (u : Clean (n4 n))
    (b : Bits (x (n8 n))) : Wide (x n) := by
  let f := x n
  have z : Bits (adj f) := (spacing p h).mp u
  have nz (j : Nat) (a : 0 < f (j+1)) : tri f j = 0 := by
    have r := b (j+1)
    rw [(ninth p h u).1,delay,delay] at r
    change carry2 f j + carry2 f (j+1+1) + rem2 f j ≤ 1 at r
    unfold carry2 rem2 at r
    have v := prev f (j+1+1)
    rw [delay] at v
    have l := prev f j
    have k := cap2 z j
    unfold tri
    omega
  have t (j : Nat) : tri f j ≤ 1 := by
    cases j with
    | zero => exact (at_four p h).1 0
    | succ j =>
      have a := z j
      by_cases g : 0 < f (j+1)
      · have d := nz j g
        have := z (j+1)
        simp only [adj,tri,delay] at *
        omega
      · simp only [adj,tri,delay] at *
        omega
  intro j
  change quad f j ≤ 1
  cases j with
  | zero => exact (at_four p h).1 0
  | succ j =>
    have a := t j
    have r := z (j+1)
    rw [quad,delay]
    by_cases e : 0 < f (j+1)
    · have := nz j e; unfold adj at r; omega
    · omega

theorem exact_nine (p : 0 < n) (h : Four n) (w : Wide (x n)) :
    Clean (n4 n) ∧ Four (n8 n) ∧ x (n8 n) = quad (x n) := by
  have c := (spacing p h).mpr (simple_wide w).2
  obtain ⟨a,g,t⟩ := ninth p h c
  obtain ⟨d,e⟩ := partition w
  have eq : x (n8 n) = quad (x n) := by
    funext j
    rw [a,d,e]
    cases j <;> simp only [quad,tri,delay] <;> omega
  have pals : hit (n8 n) = 1 := by
    apply digits_eq
    intro j
    rw [eq]
    cases j with
    | zero => rw [g]; exact front_one p h.1 (at_four p h).1
    | succ j =>
      rw [t,d,e]
      simp only [quad,tri,delay]
      omega
  exact ⟨c,four_of_bits (pos_step p 8) pals (by rw [eq]; exact w),eq⟩

#print axioms FourPhase.Early.necessary
#print axioms FourPhase.Early.exact_nine
end FourPhase.Early
