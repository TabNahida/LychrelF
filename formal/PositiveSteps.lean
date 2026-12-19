import EvenEntrance

/-!
VanLandingham's convention tests the result of the first addition and every
subsequent result. Keep the step-zero predicate in Coded for compatibility.
The reverse-and-add orbit always continues through a palindrome.
-/
namespace VanLandingham
open Ordinary PowerBases PowerAncestors EvenEntrance
variable {b n t i : Nat}

/-- Avoidance at strictly positive times. -/
def Lychrel (b n : Nat) : Prop :=
  0 < n ∧ ∀ t : Nat, 0 < t → orbit b n t ≠ rev b (orbit b n t)

/-- The first palindrome after at least one addition. -/
def First (b n t : Nat) : Prop :=
  0 < t ∧ orbit b n t = rev b (orbit b n t) ∧
    ∀ i : Nat, 0 < i → i < t → orbit b n i ≠ rev b (orbit b n i)

theorem strict_iff (hb : 1 < b) :
    Coded.Lychrel hb n ↔ Lychrel b n ∧ n ≠ rev b n := by
  rw [equivalence hb]
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨⟨hn,fun i _ => h i⟩,h 0⟩
  · rintro ⟨⟨hn,h⟩,diff⟩
    refine ⟨hn,?_⟩
    rintro (_|i)
    · exact diff
    · exact h _ (by omega)

theorem of_strict {hb : 1 < b} (h : Coded.Lychrel hb n) : Lychrel b n :=
  ((strict_iff hb).mp h).1

theorem shift (b n t : Nat) : orbit b n (t+1) = orbit b (n + rev b n) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [orbit, ih, ← orbit]

theorem next_iff (hb : 1 < b) (hn : 0 < n) :
    Lychrel b n ↔ Coded.Lychrel hb (n + rev b n) := by
  rw [equivalence hb]
  constructor
  · intro h
    refine ⟨by omega, fun t => ?_⟩
    rw [← shift]
    exact h.2 _ (by omega)
  · intro h
    refine ⟨hn,?_⟩
    rintro (_|t) ht
    · omega
    · rw [shift]
      exact h.2 t

/-- The entire prefix up to and including A is safe at positive times.
The possible palindromic input is at the largest possible depth. -/
theorem safe_before (hb : 1 < b) (even : b%2 = 0) (h : layer b t n)
    (hi : 0 < i) (le : i ≤ t) : orbit b n i ≠ rev b (orbit b n i) := by
  have hit : orbit b (orbit b n i) (t-i) = (a b).num b 0 := by
    rw [orbit_eq hb,orbit_eq hb,← Coded.iterate_sum,Nat.add_sub_of_le le,← orbit_eq hb]
    exact reaches hb h
  have rest := (even_ancestors hb even (increasing hb (positive hb h) i).1 (t-i)).mp hit
  intro eq
  obtain ⟨q,m,odd,size⟩ := decompose (by omega : 0 < b)
  have top := (only_mirror hb even size odd rest eq).2.1
  have bound := depth_bound size odd h
  omega

theorem append_at {v : Nat} (hb : 1 < b) (hit : orbit b n t = v) (u : Nat) :
    orbit b n (t+u) = orbit b v u := by
  rw [orbit_eq hb,Coded.iterate_sum,← orbit_eq hb n t,hit,← orbit_eq hb]

theorem target_diff (hb : 1 < b) : read b (start b) ≠ rev b (read b (start b)) := by
  have ok : canonical b (start b) := by simp [canonical,allowed,start]; omega
  intro h
  have e := (palindrome hb _).mp h
  have val := encoded hb ok
  rw [val] at e
  rw [e] at val
  have bad := congrArg (List.map Fin.val) val
  rw [List.map_reverse,decode_word hb ok.1] at bad
  simp [start] at bad

/-- All inputs that reach A agree at positive times in every even base. -/
theorem survival_iff (hb : 1 < b) (even : b%2 = 0) (meet : visitsA b n) :
    Lychrel b n ↔ Coded.Lychrel hb (read b (start b)) := by
  obtain ⟨hn,t,hit⟩ := meet
  have h := (even_ancestors hb even hn t).mp (hit.trans (start_value b))
  constructor
  · intro good
    have hn' : 0 < read b (start b) := hit ▸ (increasing hb hn t).1
    refine (strict_iff hb).mpr ⟨⟨hn',?_⟩,target_diff hb⟩
    intro i hi
    rw [← append_at hb hit]
    exact good.2 _ (by omega)
  · intro good
    refine ⟨hn,?_⟩
    intro i hi
    by_cases early : i ≤ t
    · exact safe_before hb even h hi early
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ i)
    rw [append_at hb hit]
    exact ((equivalence hb _).mp good).2 u

/-- A positive-time counterexample in every odd base, including base 3.
[d,d,d,0,0] maps to [d,d,2d,d,d] when b = 2*d + 1. -/
theorem odd_obstruction (hb : 1 < b) (odd : b%2 = 1) :
    let d := b/2
    let x := read b [d,d,d,0,0]
    visitsA b x ∧ First b x 1 := by
  let d := b/2
  let x := read b [d,d,d,0,0]
  have hd : b = 2*d+1 := by unfold d; omega
  have ok : canonical b [d,d,d,0,0] := by simp [canonical,allowed]; omega
  have pos : 0 < x := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < b)) (leading ok)
  have eq : orbit b x 1 = mirror b b := by
    have hv : b-d-1 = d := by omega
    change x + rev b x = _
    unfold x
    rw [reverse hb ok]
    change _ = read b (five b d (b-d-1) (b-d-1) d)
    rw [hv, show five b d d d d = [d,d,2*d,d,d] by simp [five]; omega]
    simp [PowerBases.read]
    grind
  obtain ⟨_,⟨_,t,hit⟩,pal⟩ := witness hb (by simp : b = b*2^0) odd hb
  exact ⟨⟨pos,1+t,(append_at hb eq t).trans hit⟩,
    by decide,by rw [eq]; exact pal, fun i hi lt => by omega⟩

/-- The positive-time universal criterion leaves the fate of A in
general even bases as a separate question. -/
theorem all_iff (hb : 1 < b) :
    (∀ n, visitsA b n → Lychrel b n) ↔
    b%2 = 0 ∧ Coded.Lychrel hb (read b (start b)) := by
  constructor
  · intro all
    have even : b%2 = 0 := by
      apply Classical.byContradiction
      intro odd
      obtain ⟨h,f⟩ := odd_obstruction hb (by omega)
      exact (all _ h).2 1 (by decide) f.2.1
    have ok : canonical b (start b) := by simp [canonical,allowed,start]; omega
    have self : visitsA b (read b (start b)) :=
      ⟨Nat.lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < b)) (leading ok),0,rfl⟩
    exact ⟨even,(survival_iff hb even self).mp (all _ self)⟩
  · rintro ⟨even,h⟩ n meet
    exact (survival_iff hb even meet).mpr h

theorem first_after (hb : 1 < b) (even : b%2 = 0) (hn : 0 < n)
    (meet : orbit b n t = read b (start b)) (hp : First b (read b (start b)) i) :
    First b n (t+i) := by
  have h := (even_ancestors hb even hn t).mp (meet.trans (start_value b))
  obtain ⟨hi,pal,check⟩ := hp
  refine ⟨by omega,by rw [append_at hb meet]; exact pal,?_⟩
  intro j hj lt
  by_cases early : j ≤ t
  · exact safe_before hb even h hj early
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ j)
  rw [append_at hb meet]
  exact check u (by omega) (by omega)

/-- This includes 27972, which is itself a palindrome at time zero. -/
theorem decimal_first (hn : 0 < n) (meet : orbit 10 n t = 1098900) :
    First 10 n (t+10) ∧ orbit 10 n (t+10) = 4964444694 := by
  have hb : 1 < 10 := by decide
  obtain ⟨eq,hit,pal,check⟩ := decimal_target
  refine ⟨first_after hb (by decide) hn (meet.trans eq.symm) ?_,(append_at hb meet 10).trans hit⟩
  rw [eq]
  exact ⟨by decide,by rw [hit]; exact pal.symm,fun i _ hi => check ⟨i,hi⟩⟩

#print axioms VanLandingham.strict_iff
#print axioms VanLandingham.of_strict
#print axioms VanLandingham.next_iff
#print axioms VanLandingham.survival_iff
#print axioms VanLandingham.odd_obstruction
#print axioms VanLandingham.all_iff
#print axioms VanLandingham.first_after
#print axioms VanLandingham.decimal_first

end VanLandingham
