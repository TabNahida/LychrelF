import DecimalBands

/-! A finite prefix cover of every actual decimal growth sequence. -/
namespace DecimalTypical
open Middle (pair upper next width)
open Ordinary (orbit rev)
set_option maxHeartbeats 3000000
abbrev Menu := List (List Nat)

def patterns : Menu := [
    [0,0,0,0,1,0],
    [0,0,0,0,1,1,1,0,0,0],
    [0,0,0,1,0],
    [0,0,0,1,1,0,0,0],
    [0,0,0,1,1,1,0,0,0],
    [0,0,1,0,0,0],
    [0,0,1,0,0,1,0],
    [0,0,1,0,0,1,1,0],
    [0,0,1,0,0,1,1,1,0,0,0],
    [0,0,1,0,1,0],
    [0,0,1,0,1,1,0,0,0],
    [0,0,1,0,1,1,1,0,0,0],
    [0,0,1,1,0,0,0],
    [0,0,1,1,1,0,0,0],
    [0,1,0,0,0,0],
    [0,1,0,0,0,1,0],
    [0,1,0,0,0,1,1,0],
    [0,1,0,0,0,1,1,1,0,0,0],
    [0,1,0,0,1,0],
    [0,1,0,0,1,1,0],
    [0,1,0,0,1,1,1,0,0,0],
    [0,1,0,1,0],
    [0,1,0,1,1,0,0,0],
    [0,1,0,1,1,1,0,0,0],
    [0,1,1,0,0,0],
    [0,1,1,1,0,0,0],
    [1,0,0,0],
    [1,0,0,1,0],
    [1,0,0,1,1,0],
    [1,0,0,1,1,1,0,0,0],
    [1,0,1,0,0,0],
    [1,0,1,0,0,1,0],
    [1,0,1,0,0,1,1,0],
    [1,0,1,0,0,1,1,1,0,0,0],
    [1,0,1,0,1,0],
    [1,0,1,0,1,1,0,0,0],
    [1,0,1,0,1,1,1,0,0,0],
    [1,0,1,1,0,0,0],
    [1,0,1,1,1,0,0,0],
    [1,1,0,0,0],
    [1,1,1,0,0,0]]

def path (x : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => gain x :: path (next 10 x) n

def rest (g : Nat) (a : Menu) :=
  a.filterMap fun w => match w with
  | [] => none
  | b::u => if b = g then some u else none

theorem lift {g : Nat} {a : Menu} {s : List Nat} (p : s ∈ rest g a) : g::s ∈ a := by
  obtain ⟨u,h,f⟩ := List.mem_filterMap.mp p
  cases u with
  | nil => cases f
  | cons b u =>
    change (if b = g then some u else none) = some s at f
    split at f
    · simp_all
    cases f

def ready (q : Nat) (a : Menu) : Nat → Bool
  | 0 => [] ∈ a
  | t+1 => decide ([] ∈ a) || [0,1].all fun h =>
      ready (head q h) (rest ((q+h)/10) a) t

theorem matched {q x t : Nat} {a : Menu} (p : 0 < x) (e : q = pair ten x 0)
    (test : ready q a t = true) :
    ∃ k, k ≤ t ∧ path x k ∈ a := by
  induction t generalizing a x q with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_⟩
    simpa [ready,path] using test
  | succ t ih =>
    rw [ready,Bool.or_eq_true] at test
    rcases test with stop|cont
    · exact ⟨0,by omega,of_decide_eq_true stop⟩
    have bit : upper ten x 1 ∈ [0,1] := by
      simpa using Middle.bit ten (n:=x) (j:=1)
    have m := List.all_eq_true.mp cont _ bit
    have eq : (q+upper ten x 1)/10 = gain x := by
      rw [e]
      exact (small_high (i:=0) (Middle.width_pos ten p)).2.symm
    rw [eq] at m
    obtain ⟨k,l,z⟩ := ih (x:=next 10 x) (by unfold next; omega)
      (by rw [new_head p,←e]) m
    exact ⟨k+1,by omega,lift z⟩

theorem all_heads : (List.range 18).all (fun q => ready (q+1) patterns 11) = true := by
  decide +kernel

theorem coverage {x : Nat} (p : 0 < x) : ∃ k, k ≤ 11 ∧ path x k ∈ patterns := by
  have q := Middle.outer_pos ten p
  have r := peek x 0
  apply matched p (rfl : pair ten x 0 = _)
  have := List.all_eq_true.mp all_heads (pair ten x 0-1) (List.mem_range.mpr (by omega))
  rwa [show pair ten x 0-1+1 = pair ten x 0 by omega] at this

/-- A guarded run, reached on the actual prefix, protects the remaining
positive times. A separate fixed initial zone handles the first twelve. -/
def located (x T : Nat) := ∃ a L, Marker.Run ten x a L ∧ 2 ≤ a ∧
  a+L+4 ≤ width ten x ∧ 45*T+332 ≤ 61*L

theorem protected_range {v : Nat → Frame → Nat} (cert : Certificate v)
    {x T a b : Nat} (start : Zone x a b) (fit : a+b+13 ≤ width ten x)
    (initial : x ≠ rev 10 x)
    (w : ∀ k, k ≤ 11 → path x k ∈ patterns → located (orbit 10 x k) T)
    (j : Nat) (le : j ≤ T) :
    orbit 10 x j ≠ rev 10 (orbit 10 x j) := by
  by_cases short : j ≤ 12
  · cases j with
    | zero => exact initial
    | succ t => exact lifetime cert start t (by omega)
  obtain ⟨k,h,m⟩ := coverage (Middle.positive ten (n:=x) (by omega))
  obtain ⟨c,L,r,u,f,d⟩ := w k h m
  rw [show j=k+(j-k-2+2) by omega,Middle.shift]
  exact run_time cert r u f _ (by omega)

#print axioms DecimalTypical.coverage
#print axioms DecimalTypical.protected_range
end DecimalTypical
