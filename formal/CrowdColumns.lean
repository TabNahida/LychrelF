import CrowdAges
/-!
For an interval of l+1 fixed sums, charge its last l/2+1 pre-birth rows
to sites not covered by any such interval. At each right endpoint the
charged stretches are disjoint. Only the first occurrence is free.
-/
namespace DecimalCrowds
open DecimalRoots
variable {x i l n t r : Nat}

theorem stretches (p q : Nat → Prop) (r : Nat)
    (disjoint : ∀ t, p t → ¬ q t)
    (last : ∀ t, p t → ∃ b, b≤t ∧
      (∀ s, b≤s → s+5≤t → ¬ p s) ∧ (∀ s, s<b → b≤s+r → q s))
    (n : Nat) : r * tally n p ≤ 5*r + 5*tally n q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ t =>
      by_cases e : p t
      · obtain ⟨b,bt,after,before⟩ := last t e
        let c := b-r
        have cb : c≤b := by unfold c; omega
        have eq0 : tally b p=tally c p := by
          apply away cb
          exact fun j lo hi h => disjoint j h (before j hi (by unfold c at lo; omega))
        have cost : tally (t+1) p ≤ tally c p+5 := by
          let d := max b (t+1-5)
          have u : tally d p = tally b p := by
            apply away (by unfold d; omega)
            exact fun j lo hi => after j lo (by unfold d at hi; omega)
          have v := segment p (show d≤t+1 by unfold d; omega)
          unfold d at *
          omega
        by_cases short : b<r
        · have : c=0 := by unfold c; omega
          rw [this,empty] at cost
          have := Nat.mul_le_mul_left r cost
          rw [Nat.mul_comm r (0+5)] at this
          omega
        have full := filled (p:=q) cb (fun j lo hi => before j hi (by unfold c at lo; omega))
        have step := ih c (by omega)
        have z := Nat.mul_le_mul_left r cost
        rw [Nat.mul_add, Nat.mul_comm r 5] at z
        have eq1 : c+r=b := by unfold c; omega
        have u := more q (show b≤t+1 by omega)
        omega
      · have := ih t (by omega)
        rw [addone t p,no e,Nat.add_zero]
        have := more q (show t≤t+1 by omega)
        omega

def charge (x l i : Nat) := l ≤ i ∧ Cold x (i-l/2) l
def tip (x l i : Nat) := Edge x i l
def hole (x l i : Nat) := Short x i l
def free (x l i : Nat) := Cold x i l
noncomputable abbrev totalAt (x n t l : Nat) (P : Nat → Nat → Nat → Prop) :=
  area t n (fun s => P (O x s) l)

theorem oneColumn (p : 0 < x) (w : i+l<W x) (t : Nat) :
    (l/2+1) * tally t (fun s => tip (O x s) l i) ≤
    5*(l/2+1) + 5*tally t (fun s => charge (O x s) l i) := by
  apply stretches
  · rintro s ⟨⟨a,e,h⟩,_⟩ ⟨_,c⟩
    exact c ⟨a,by omega,by omega,h⟩
  · intro s h
    obtain ⟨b,u,v,k⟩ := latest p w (show Edge (O x s) i l from h)
    obtain ⟨a,z,_⟩ := h.1
    exact ⟨b,u,v,fun j j1 j2 => ⟨by omega,k j j1 j2⟩⟩

theorem columns (p : 0<x) (w : n+l≤W x) (t : Nat) :
    (l/2+1) * totalAt x n t l tip ≤
      5*(l/2+1)*n + 5*totalAt x n t l free := by
  have col := acc_le (n:=n) (fun i hi =>
    oneColumn p (show i+l<W x by omega) t)
  rw [acc_mul,acc_add,acc_const,acc_mul,Nat.mul_comm n] at col
  have u : totalAt x n t l charge ≤ totalAt x n t l free := by
    apply acc_le
    intro s _
    exact offset (k:=l/2) (fun i _ h => ⟨by have := h.1; omega,h.2⟩)
  have v : (l/2+1) * totalAt x n t l tip ≤
      5*(l/2+1)*n + 5*totalAt x n t l charge := by
    unfold totalAt
    rw [transpose,transpose t n (fun s => charge (O x s) l)]
    exact col
  omega

#print axioms columns
end DecimalCrowds
