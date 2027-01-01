import MomentTally

/-! A property of the future can exclude the initial palindrome. At most one input per nonempty class is lost. -/
namespace DecimalMoment
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle DecimalShare
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {u v w : W} {q n k i j b x y z : Nat} {s t : Cut} {a : D}
variable {qs : List Nat} {ws : List W}

open Classical
open Ordinary (rev)
variable {P : W → Prop}

def stable (P : W → Prop) :=
  ∀ w, P w → ∀ u : W, 0<lead u → u.length=w.length → mirrorSum u=mirrorSum w →
    value u≠rev 10 (value u) → P u

def hit (P : W → Prop) (w : W) := P w ∧ reached w
def root (P : W → Prop) (w : W) := P w ∧ ¬reached w

theorem equal_sum (h : 0<lead w) : mirrorSum w=value w+rev 10 (value w) := by
  rw [←repSum,canonical h]

theorem one_missing (h : stable P) (e : ∃ z, v=middle z)
    (m : w∈family q qs v) (p : P w) :
    ((family q qs v).filter (fun u => decide (¬P u))).length≤1 := by
  obtain ⟨z,rfl⟩ := e
  have pr := profile.mp (List.mem_filter.mp m).1
  have f := full pr (show Given (mirrorSum w) w.length w from ⟨leading_of m,rfl,rfl⟩)
  have d : ((family q qs (middle z)).filter (fun u => decide (¬P u))).Nodup :=
    List.Pairwise.filter _ (family_distinct _ _ _)
  refine d.length_le_of_subset (l₂:=[rep (mirrorSum w/2)]) ?_
  intro a i
  obtain ⟨g,t⟩ := List.mem_filter.mp i
  obtain ⟨lead,sz,id⟩ := (f a).mp g
  have bad : ¬P a := of_decide_eq_true t
  have pal : value a=rev 10 (value a) := Classical.byContradiction (fun l => bad (h w p a lead sz id l))
  rw [equal_sum lead,←pal] at id
  exact List.mem_singleton.mpr (by rw [show mirrorSum w/2=value a by omega,canonical lead])

theorem selected (P : W → Prop) (xs : List W) :
    add xs (unit P)=(xs.filter fun w => decide (P w)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change unit P x+add xs (unit P)=_
    by_cases p : P x <;> simp [unit,p,ih,Nat.add_comm]

theorem half (h : stable P) (e : ∃ z, v=middle z)
    (nonempty : group P q qs v≠0) : DecimalMiddle.ways qs≤2*group P q qs v := by
  have nz : ((family q qs v).filter fun w => decide (P w))≠[] := by
    rw [group,selected] at nonempty
    intro k
    exact nonempty (by rw [k];rfl)
  obtain ⟨a,g⟩ := List.exists_mem_of_ne_nil _ nz
  obtain ⟨m,p⟩ := List.mem_filter.mp g
  have r := one_missing h e m (of_decide_eq_true p)
  have l (xs : List W) :
      xs.length=add xs (unit P)+(xs.filter (fun w => decide (¬P w))).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change xs.length+1=unit P x+add xs (unit P)+_
      by_cases b : P x <;> simp [unit,b,ih] <;> omega
  have c := l (family q qs v)
  have d : 0<(family q qs v).length := List.length_pos_of_mem m
  have a : 0<(firstPairs q).length := by
    rw [family_size] at d;exact Nat.pos_of_mul_pos_right d
  have s := Nat.le_mul_of_pos_left (DecimalMiddle.ways qs) a
  rw [←family_size q qs v] at s
  unfold group at *
  omega

theorem hit_le (P : W → Prop) (q : Nat) (qs : List Nat) (v : W) :
    group (hit P) q qs v≤group P q qs v := by
  refine add_le fun w _ => ?_
  by_cases a : P w <;> by_cases b : reached w <;> simp [unit,hit,a,b]

theorem hit_cap (P : W → Prop) (v : W) (g : legal (q::qs)) :
    group (hit P) q qs v≤estimate q qs := by
  have nd : ((family q qs v).filter fun w => decide (hit P w)).Nodup :=
    List.Pairwise.filter _ (family_distinct _ _ _)
  rw [group,selected]
  refine Nat.le_trans (nd.length_le_of_subset ?_) (estimate_bound v g)
  intro a i
  obtain ⟨p,t⟩ := List.mem_filter.mp i
  exact ((exact_nonroots _ _ _).2 a).mpr ⟨p,(of_decide_eq_true t).2⟩

#print axioms one_missing
#print axioms half
#print axioms hit_cap
end DecimalMoment
