import MiddleRoutes

/-! Count the distinct decimal starts with no positive predecessor.
A prefix beginning 18,17 also makes every candidate nonpalindromic. -/
namespace DecimalMiddle
open Coded ImagePairs DecimalAncestor DecimalObstruction
set_option maxHeartbeats 3300000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

def roots (qs : List Nat) (ws : List W) :=
  (flank qs ws).filter fun w => !(state w .a)

theorem root_exact (qs : List Nat) (nd : ws.Nodup) :
    (roots (18::qs) ws).Nodup ∧ ∀ v, v∈roots (18::qs) ws ↔
      v∈flank (18::qs) ws ∧ NoParent (value v) := by
  refine ⟨List.Pairwise.filter _ (distinct _ nd),?_⟩
  intro v
  rw [roots,List.mem_filter]
  refine and_congr_right fun h => ?_
  rw [Bool.not_eq_true',←Bool.not_eq_true,parent h]
  simp [NoParent]

theorem natural_values (qs : List Nat) (nd : ws.Nodup) :
    ((roots (18::qs) ws).map value).Nodup ∧
    ∀ v∈roots (18::qs) ws, 0<value v := by
  have pos (v : W) (h : v∈roots (18::qs) ws) := leading (((root_exact qs nd).2 v).mp h).1
  refine ⟨?_,fun v h => positiveValue (pos v h)⟩
  have d := (root_exact qs nd).1
  generalize roots (18::qs) ws = l at pos d ⊢
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at d
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (fun w h => pos w (List.mem_cons_of_mem _ h)) d.2⟩
    rintro e
    obtain ⟨b,h,g⟩ := List.mem_map.mp e
    have eq : b=a := by
      rw [←canonical (pos b (List.mem_cons_of_mem _ h)),←canonical (pos a (by simp)),g]
    exact d.1 (eq ▸ h)

theorem different (h : w∈flank (18::17::qs) ws) :
    value w≠Ordinary.rev 10 (value w) := by
  intro e
  have pal := (Ordinary.palindrome (by decide : 1<10) _).mp e
  have sym : rep (value w)=(rep (value w)).reverse := by
    unfold rep
    rw [List.reverse_reverse]
    exact pal.symm
  rw [canonical (leading h)] at sym
  obtain ⟨v,g,rfl⟩ := nines h
  obtain ⟨a,b,u,_,q,rfl⟩ := member.mp g
  have inner : wrap a u b=wrap b u.reverse a := by
    have eq : wrap 9 (wrap a u b) 9=wrap 9 (wrap b u.reverse a) 9 := by
      simpa [wrap] using sym
    exact (unwrap eq).2.2
  have := (unwrap inner).1
  omega

theorem balance (qs : List Nat) (ws : List W) :
    (roots qs ws).length+((flank qs ws).filter fun w => state w .a).length=
    ways qs*ws.length := by
  rw [roots,←size]
  generalize flank qs ws = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : state x .a <;> simp [e] <;> omega

theorem fixed_count (qs : List Nat) (v : W) :
    (roots qs [v]).length+((run qs .a).filter (state v)).length=ways qs := by
  rw [←fixed,balance]
  simp

theorem uniform (qs : List Nat) (v : W) :
    ways qs≤(roots qs [v]).length+(run qs .a).length := by
  have := List.length_filter_le (state v) (run qs .a)
  have h := fixed_count qs v
  omega

def aligned (s : Cut) := s.hi==s.lo

theorem even_sum (cs : List Cut) (k : Nat) :
    2*((cs.map (ones (levels (2*k)))).sum)+cs.length=
      cs.length*19^k+2*(cs.filter aligned).length := by
  induction cs with
  | nil => simp
  | cons i cs ih =>
    have g := cut_even k
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul cs.length]
    rw [show ones (levels (2*k)) i=countAt (2*k) i from rfl]
    cases i <;> simp [aligned,Cut.hi,Cut.lo] <;> omega

theorem all_even (qs : List Nat) (k : Nat) :
    2*(roots qs (levels (2*k))).length+(run qs .a).length*19^k+
      2*((run qs .a).filter aligned).length=
    2*(ways qs*10^(2*k))+(run qs .a).length := by
  have e := balance qs (levels (2*k))
  rw [recognized,level_size] at e
  have := even_sum (run qs .a) k
  omega

theorem odd_sum (cs : List Cut) (k : Nat) :
    (cs.map (ones (levels (2*k+1)))).sum=cs.length*(5*19^k) := by
  induction cs with
  | nil => simp
  | cons i cs ih =>
    have h : ones (levels (2*k+1)) i=5*19^k := cut_odd k i
    rw [List.map_cons,List.sum_cons,h,ih,List.length_cons,Nat.succ_mul cs.length,Nat.add_comm]

theorem all_odd (qs : List Nat) (k : Nat) :
    (roots qs (levels (2*k+1))).length+(run qs .a).length*(5*19^k)=
      ways qs*10^(2*k+1) := by
  have e := balance qs (levels (2*k+1))
  rw [recognized,odd_sum,level_size] at e
  exact e

#print axioms all_even
#print axioms root_exact
end DecimalMiddle
