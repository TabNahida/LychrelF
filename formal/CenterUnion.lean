import CenterFormula

/-! Inclusion-exclusion for the two possible widths of a parent.
The intersection is a separate count, not an independence assumption. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 2300000
variable {u v w l r : W} {x y z b n : Nat} {s t : Cut} {a c : D}

def ok (v : W) := live (state v)
def overlap (v : W) := ok v && ok v.tail
def common (n : Nat) := ((words n).filter overlap).length

theorem lengths {a b : List W} (ha : a.Nodup) (hb : b.Nodup)
    (eq : ∀ w, w∈a ↔ w∈b) : a.length=b.length := by
  exact Nat.le_antisymm (ha.length_le_of_subset (fun {w} h => (eq w).mp h))
    (hb.length_le_of_subset (fun {w} h => (eq w).mpr h))

theorem words_count (n : Nat) : (words n).length=10^n := by
  rw [←level_size]
  exact lengths (distinct n) (once n) fun _ => (all_words _ _).trans (listed _ _).symm

theorem support_count (n : Nat) : ((words n).filter ok).length=supportSize n := by
  rw [←closed_form]
  refine lengths (List.Pairwise.filter ok (distinct n)) (distinct_accepted n).1 ?_
  intro v
  rw [List.mem_filter,all_words,(distinct_accepted n).2,support (scan_ok _ v (Nat.le_refl _))]
  rfl

theorem tail_count (n : Nat) :
    ((words (n+1)).filter fun w => ok w.tail).length=10*supportSize n := by
  have a (c : D) (l : List W) : ((l.map (List.cons c)).filter fun w => ok w.tail).length=
      (l.filter ok).length := by
    induction l with
    | nil => rfl
    | cons u v ih => cases e : ok u <;> simp [e,ih]
  have g (ds : List D) :
      ((ds.flatMap fun c => (words n).map (List.cons c)).filter fun w => ok w.tail).length=
        ds.length*supportSize n := by
    induction ds with
    | nil => simp
    | cons d l ih =>
      rw [List.flatMap_cons,List.filter_append,List.length_append,ih,a,support_count,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [words,g,List.length_finRange]

theorem partition (ws : List W) :
    (ws.filter checkWord).length + (ws.filter ok).length +
      (ws.filter fun w => ok w.tail).length = ws.length + (ws.filter overlap).length := by
  induction ws with
  | nil => rfl
  | cons w l ih =>
    have h : checkWord w=(!ok w && !ok w.tail) := rfl
    have g : overlap w=(ok w && ok w.tail) := rfl
    cases a : ok w <;> cases b : ok w.tail <;>
      simp [g,h,a,b] <;> omega

theorem identity (n : Nat) : (blockers (n+1)).length + supportSize (n+1) +
    10*supportSize n = 10^(n+1) + common (n+1) := by
  have m := partition (words (n+1))
  rw [support_count,tail_count,words_count] at m
  exact m

theorem even_bound (k : Nat) : supportSize (2*k) ≤ 2*19^k := by
  rw [←closed_form]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (even k))

theorem odd_bound (k : Nat) : supportSize (2*k+1) ≤ 20*19^k := by
  unfold supportSize
  rw [ite_eq_right (by omega),show (2*k+1)/2=k by omega]
  omega

theorem almost_all_odd (k : Nat) :
    10^(2*k+1) ≤ (blockers (2*k+1)).length + 40*19^k := by
  have := identity (2*k)
  have := even_bound k
  have := odd_bound k
  omega

theorem almost_all_even (k : Nat) :
    10^(2*k+2) ≤ (blockers (2*k+2)).length + 238*19^k := by
  have h := identity (2*k+1)
  rw [show 2*k+1+1=2*k+2 by omega] at h
  have e := even_bound (k+1)
  rw [Nat.mul_succ,Nat.pow_succ] at e
  have := odd_bound k
  omega

#print axioms identity
#print axioms almost_all_odd
#print axioms almost_all_even
end DecimalObstruction
