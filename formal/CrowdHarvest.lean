import CrowdBudget

namespace DecimalCrowds
open DecimalRoots
variable {x n k t l i s a : Nat}

-- Extract an increasing list without assuming decidable equality of sets.
theorem take (p : Nat → Prop) (h : k ≤ tally n p) :
    ∃ f : Nat → Nat, (∀ i, i<k → f i<n ∧ p (f i)) ∧
      ∀ i j, i<j → j<k → f i<f j := by
  induction n generalizing k with
  | zero =>
    rw [empty] at h
    exact ⟨fun _ => 0, fun i u => by omega, fun i j u v => by omega⟩
  | succ n ih =>
    by_cases z : k ≤ tally n p
    · obtain ⟨f,ok,inc⟩ := ih z
      exact ⟨f,fun i u => ⟨by have := (ok i u).1; omega,(ok i u).2⟩,inc⟩
    rw [addone] at h
    have last : p n := by
      apply Classical.byContradiction
      intro e
      rw [no e] at h
      omega
    rw [yes last] at h
    obtain ⟨f,ok,inc⟩ := ih (show k-1≤tally n p by omega)
    refine ⟨fun i => if i<k-1 then f i else n,fun i u => ?_,fun i j u v => ?_⟩
    · dsimp only
      split
      next z => exact ⟨by have := (ok i z).1; omega,(ok i z).2⟩
      next => exact ⟨by omega,last⟩
    · dsimp only
      rw [ite_eq_left (show i<k-1 by omega)]
      split
      next z => exact inc i j u z
      next => exact (ok i (by omega)).1

theorem obtainMany (room : 2*n+2≤W x) (supply : k+2≤tally n (hole x 0)) :
    Many x k := by
  obtain ⟨f,ok,inc⟩ := take _ supply
  refine ⟨fun i => f (i+2),fun i u => ?_,fun i j a b => inc _ _ (by omega) (by omega)⟩
  obtain ⟨b,v⟩ := ok (i+2) (by omega)
  have := inc 0 1 (by omega) (by omega)
  have := inc 1 (i+2) (by omega) (by omega)
  dsimp only
  exact ⟨by omega,by omega,zero_iff.mp v⟩

theorem sparse (few : ∀ s, s<t → tally n (hole (O x s) 0) ≤ k) :
    totalAt x n t 0 hole ≤ t*k := by
  rw [← acc_const t k]
  exact acc_le few

theorem live_count (hi : i=a+l) (room : i<n) (u : Live x a (l+1)) :
    l+1 ≤ tally n (hole x 0) := by
  have y : tally (i+1) (hole x 0)+a = tally a (hole x 0)+(i+1) := by
    apply filled (by omega)
    exact fun j v z => zero_iff.mpr (live_at u v (by omega))
  have := more (hole x 0) (show i+1≤n by omega)
  omega

theorem clear (p : 0<x) (room : 2*n+2≤W x) (late : 5*n≤t)
    (few : ∀ s, s<t → tally n (hole (O x s) 0) ≤ k) (pos : i<n) :
    hole (O x t) k i := by
  intro h
  obtain ⟨b,bt,born,all⟩ := history p (show i<W x by omega) h
  by_cases z : b=0
  · obtain ⟨a,hai,_⟩ := all 0 (by omega) (by omega)
    have hw := stepsWidth p (by omega) late
    change i=a+(k+(W (O x t)-W x)) at hai
    omega
  · obtain ⟨a,e,u⟩ := Or.resolve_left born z
    have := live_count e pos u
    have := few (b-1) (by omega)
    omega

theorem cleared (p : 0<x) (room : 2*n+2≤W x)
    (few : ∀ s, s<10*n → tally n (hole (O x s) 0) ≤ k) :
    5*n*n ≤ totalAt x n (10*n) k hole := by
  have u (t : Nat) (le : t≤5*n) : t*n ≤ totalAt x n (5*n+t) k hole := by
    induction t with
    | zero => simp
    | succ t ih =>
      have v : tally n (hole (O x (5*n+t)) k) = n := by
        have eq := filled (a:=0) (b:=n) (p:=hole (O x (5*n+t)) k) (by omega)
          (fun i _ hi => clear p room (by omega) (fun s st => few s (by omega)) hi)
        rwa [Nat.add_zero,empty,Nat.zero_add] at eq
      rw [Nat.succ_mul,show 5*n+(t+1)=5*n+t+1 by omega]
      unfold totalAt area
      rw [acc_next, v]
      exact Nat.add_le_add (ih (by omega)) (Nat.le_refl _)
  simpa only [show 5*n+5*n=10*n by omega] using u (5*n) (by omega)

#print axioms cleared
#print axioms obtainMany
end DecimalCrowds
