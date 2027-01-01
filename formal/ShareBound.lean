import ShareFamily

/-! An upper bound in terms of actual split counts, not the
decimal width. It applies to every fixed middle separately. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

def twos (q : Nat) (qs : List Nat) := binary qs+(if firstClass q=2 then 1 else 0)
def many (q : Nat) (qs : List Nat) := large qs+(if firstClass q=3 then 1 else 0)

theorem addition (ms : List W) (f g : W → Bool) :
    (ms.filter (fun w => f w || g w)).length≤(ms.filter f).length+(ms.filter g).length := by
  induction ms with
  | nil => simp
  | cons w ms ih =>
    cases a : f w <;> cases b : g w <;> simp [a,b] <;> omega

theorem simple (q : Nat) (qs : List Nat) (v : W) (g : legal (q::qs)) :
    ((family q qs v).filter (same q)).length≤if q=1 then 0 else 2^large qs := by
  split
  · subst q
    simp [same]
  · have d : ((family q qs v).filter (same q)).Nodup :=
      List.Pairwise.filter _ (family_distinct _ _ _)
    apply Nat.le_trans _ (flat_bound g v)
    apply d.length_le_of_subset
    intro w h
    obtain ⟨p,t⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp p).1,((Bool.and_eq_true _ _).mp t).2⟩

theorem exception_bound (q : Nat) (qs : List Nat) (v : W) (g : legal (q::qs)) :
    (nonroots q qs v).length≤2^many q qs*fib (twos q qs+2) := by
  have a : (nonroots q qs v).length ≤
    ((family q qs v).filter (same q)).length+(short q qs v).length :=
    addition _ _ _
  have b := simple q qs v g
  have c := short_bound q qs v
  have d : 2^large qs≤cap qs 2 :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ (positive (show 1≤binary qs+2 by omega)))
  have e : cap qs 2+2^large qs≤cap qs 3 := by
    unfold cap
    rw [fibStep (binary qs+1),Nat.mul_add]
    have h := Nat.mul_le_mul_left (2^large qs) (positive (show 1≤binary qs+1 by omega))
    rw [Nat.mul_one] at h
    change _≤_+2^large qs*fib (binary qs+2)
    omega
  have ab := Nat.le_trans a (Nat.add_le_add b c)
  have a0 : (nonroots q qs v).length≤2^large qs+cap qs 2 := by
    apply Nat.le_trans ab
    apply Nat.add_le_add <;> split <;> first | exact Nat.zero_le _ | exact Nat.le_refl _
  by_cases h : q=1
  · subst q
    change _≤cap qs 2
    simpa using ab
  by_cases t : q=18
  · subst q
    change _≤cap qs 2
    exact Nat.le_trans (show (nonroots 18 qs v).length≤2^large qs by simpa using ab) d
  by_cases u : q=2 ∨ q=17
  · have k : firstClass q=2 := by simp [firstClass,h,t,u]
    rw [many,twos,k]
    change _≤cap qs 3
    omega
  have k : firstClass q=3 := by simp [firstClass,h,t,u]
  rw [many,twos,k]
  change _≤2^(large qs+1)*fib (binary qs+2)
  rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
  change _≤2*cap qs 2
  omega

theorem product_step {a b m t k : Nat}
    (good : m≥2^a*3^b) (pos : 1≤t) (classify : min 3 t=k) :
    2^(a+(if k=2 then 1 else 0))*3^(b+(if k=3 then 1 else 0))≤t*m := by
  by_cases z : t=1
  · subst t
    simp at classify
    subst k
    simpa using good
  by_cases e : t=2
  · subst t
    simp at classify
    subst k
    change 2^(a+1)*3^b≤2*m
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 good
  have : k=3 := by omega
  rw [this]
  change 2^a*3^(b+1)≤t*m
  rw [Nat.pow_succ,Nat.mul_comm _ 3,Nat.mul_left_comm]
  exact Nat.mul_le_mul (by omega) good

theorem product_lower (g : legal qs) :
    2^binary qs*3^large qs≤DecimalMiddle.ways qs := by
  induction qs with
  | nil => decide +kernel
  | cons q qs ih =>
    obtain ⟨le,p⟩ := split_valid g
    have e := local_edges q le
    have a : binary (q::qs)=binary qs+(if options q=2 then 1 else 0) := by
      by_cases h : options q=2 <;> simp [binary,h]
    have b : large (q::qs)=large qs+(if options q=3 then 1 else 0) := by
      by_cases h : options q=3 <;> simp [large,h]
    rw [a,b,DecimalMiddle.ways]
    exact product_step (ih p) (by rw [e.1];omega) e.2.1

theorem family_lower (v : W) (pos : 0<q) (g : legal (q::qs)) :
    2^twos q qs*3^many q qs≤(family q qs v).length := by
  obtain ⟨le,p⟩ := split_valid g
  have e := local_edges q le
  rw [family_size]
  exact product_step (product_lower p) (by rw [e.2.2.1];omega)
    (e.2.2.2.1.resolve_left (by omega))

#print axioms exception_bound
#print axioms family_lower
end DecimalShare
