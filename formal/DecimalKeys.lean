import KeyCount

namespace DecimalKeys
open DecimalStrip (ten W restore mirror)
open ColumnTape (num Legal)
set_option maxHeartbeats 1300000
variable {x y i j k m n r w z a b : Nat}

variable {f : Nat → Nat}

theorem partition (xs : List Nat) (p : Nat → Prop) [DecidablePred p] :
    (xs.filter (fun x => decide (p x))).length+
    (xs.filter (fun x => !decide (p x))).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x <;> simp [h] <;> omega

theorem abundance (len : w/2=m+1) (d : Label w f) :
    ∃ ys : List Nat, ys.Nodup ∧ 9*11^m ≤ ys.length+3^m+4^m ∧
      ∀ y ∈ ys, y ∈ starters w f ∧ Root y := by
  classical
  let xs := starters w f
  have v : 2≤w := by omega
  obtain ⟨nd,h,all⟩ := fullness v d
  have cnt : xs.length=9*11^m := by
    rw [show xs=starters w f from rfl,h,show w/2-1=m by omega]
  let flat := fun x => decide (Close w false x)
  let less := fun x => decide (Close w true x)
  let a := xs.filter flat
  let rest := xs.filter (fun x => !flat x)
  let b := rest.filter less
  let ys := rest.filter (fun x => !less x)
  have nr : rest.Nodup := nd.filter _
  have sub (x : Nat) (l : x ∈ rest) : x ∈ xs := (List.mem_filter.mp l).1
  have u : a.length+rest.length=xs.length := partition xs (Close w false)
  have q : b.length+ys.length=rest.length := partition rest (Close w true)
  have ca : a.length≤3^m := by
    apply few (s:=false) len d (nd.filter _)
    · exact fun x h => all x (List.mem_filter.mp h).1
    · exact fun x h => of_decide_eq_true (List.mem_filter.mp h).2
  have cb : b.length≤4^m := by
    apply few (s:=true) len d (nr.filter _)
    · exact fun x h => all x (sub x (List.mem_filter.mp h).1)
    · exact fun x h => of_decide_eq_true (List.mem_filter.mp h).2
  refine ⟨ys,nr.filter _,by omega,?_⟩
  intro y i
  obtain ⟨s,n⟩ := List.mem_filter.mp i
  obtain ⟨k,o⟩ := List.mem_filter.mp s
  refine ⟨k,?_⟩
  apply Classical.byContradiction
  intro no
  rcases split_bad v (all y k) no with l|l
  · simp [flat,l] at o
  · simp [less,l] at n

/-- A maximum class of positive decimal starts, all of which are
palindrome-free at positive times through s+3. Almost all also qualify
at time zero and have no parent of any width. -/
theorem lasting (v : 14≤w) (len : w/2=m+1)
    (s : Nat) (bound : 45*s+332≤61*span w) :
    ∃ z, ∃ xs ys : List Nat,
      xs.Nodup ∧ xs.length=9*11^m ∧
      (∀ x, x ∈ xs ↔ Family w z x) ∧
      (∀ x ∈ xs, ∀ i, 1≤i → i≤s+3 →
        Ordinary.orbit 10 x i≠Ordinary.rev 10 (Ordinary.orbit 10 x i)) ∧
      ys.Nodup ∧ 9*11^m ≤ ys.length+3^m+4^m ∧ (∀ y ∈ ys, y ∈ xs ∧ Root y) := by
  have large : 2≤w := by omega
  have d := label_ok w
  obtain ⟨a,h,k⟩ := fullness large d
  obtain ⟨ys,b,j,r⟩ := abundance len d
  rw [show w/2-1=m by omega] at h
  exact ⟨target w (label w),starters w (label w),ys,a,h,membership large d,
    fun x u => protected_steps v (k x u) s bound,b,j,r⟩

theorem example_bound : 45*135537+332≤61*span 100001 := by decide

#print axioms abundance
#print axioms lasting

end DecimalKeys
