import DecimalIntervals

/-!
An interior sum from 2 through 16 admits a split excluding both possible
predecessor widths. Such a sum must appear within two more additions,
without losing the required supply of active pairs.
-/
namespace DecimalRoots
variable {x i k : Nat}

def MiddleSum (v : Nat) := 2 ≤ v ∧ v ≤ 16
def Pivot (x i : Nat) := 2 ≤ i ∧ 2*i+2 ≤ W x ∧ MiddleSum (Q x i)
def Ready (x : Nat) := ∃ i, Pivot x i

theorem weak (a : Available x i) (r : ¬ Ready x) :
    Q x i = 1 ∨ Q x i = 17 := by
  obtain ⟨u,v,f⟩ := a
  have : ¬ MiddleSum (Q x i) := fun e => r ⟨i,u,by omega,e⟩
  unfold Active at f
  unfold MiddleSum at this
  omega

theorem digits {x i : Nat} (v : i < W x) :
    (Q x i = 1 → 1 ≤ L (T x) i ∧ L (T x) i ≤ 2 ∧
      1 ≤ H (T x) (i+E x) ∧ H (T x) (i+E x) ≤ 2) ∧
    (Q x i = 17 → 7 ≤ L (T x) i ∧ L (T x) i ≤ 8 ∧
      7 ≤ H (T x) (i+E x) ∧ H (T x) (i+E x) ≤ 8) := by
  have := lo x i
  have := hi x i v
  have := lb x i
  have := lb x (i+1)
  have := ub x i
  have := ub x (i+1)
  have := wl (T x) i
  have := wh (T x) (i+E x)
  omega

theorem stays (p : 0<x) (a : Available x i) (r : ¬ Ready x) : Available (T x) i := by
  have z := weak a r
  obtain ⟨u,v,_⟩ := a
  have := digits (x:=x) (i:=i) (by omega)
  have := wh (T x) i
  have := plus x p
  refine ⟨u,by omega,?_⟩
  unfold Active
  rw [total]
  omega

theorem persists (p : 0<x) (m : Many x k) (r : ¬ Ready x) : Many (T x) k := by
  obtain ⟨f,g,b⟩ := m
  exact ⟨f,fun j h => stays p (g j h) r,b⟩

theorem must_grow (p : 0<x) (a : Available x i) (r : ¬ Ready x)
    (s : ¬ Ready (T x)) : E x = 1 := by
  have z := weak a r
  have y := weak (stays p a r) s
  obtain ⟨u,v,_⟩ := a
  have d := digits (x:=x) (i:=i) (by omega)
  have := eb x
  rw [total] at y
  by_cases z0 : E x = 0
  · simp only [z0,Nat.add_zero] at d
    omega
  · omega

theorem in_two (p : 0<x) (a : Available x i) (r : ¬ Ready x)
    (s : ¬ Ready (T x)) : Ready (T (T x)) := by
  have g := must_grow p a r s
  have pp : 0 < T x := by unfold T Middle.next; omega
  have b := stays p a r
  have z := weak a r
  have y := weak b s
  obtain ⟨u,v,_⟩ := a
  have d := digits (x:=x) (i:=i) (by omega)
  rw [g] at d
  have w := plus x p
  have z' : Q (T x) (i+1) = 1 ∨ Q (T x) (i+1) = 17 := by
    have ne : ¬ MiddleSum (Q (T x) (i+1)) := fun v' =>
      s ⟨i+1,by omega,by omega,v'⟩
    have := wl (T x) (i+1)
    unfold MiddleSum at ne
    rw [total] at ne
    rw [total]
    omega
  have same : Q (T x) i = Q (T x) (i+1) := by
    have := wh (T x) i
    have := wl (T x) (i+1)
    rw [total] at y z'
    rw [total,total]
    omega
  have e := must_grow pp b s
  apply Classical.byContradiction
  intro no
  have e1 := e no
  have left := digits (x:=T x) (i:=i) (by omega)
  rw [e1] at left
  have right := digits (x:=T x) (i:=i+1) (by omega)
  have w' := plus (T x) pp
  apply no
  refine ⟨i+1,by omega,by omega,?_⟩
  unfold MiddleSum
  rw [total]
  omega

theorem prepare (p : 0<x) (size : 0<k) (m : Many x k) :
    ∃ u, u≤2 ∧ Many (O x u) k ∧ Ready (O x u) := by
  by_cases r : Ready x
  · exact ⟨0,by decide,m,r⟩
  have n := persists p m r
  by_cases s : Ready (T x)
  · exact ⟨1,by decide,n,s⟩
  obtain ⟨f,h,_⟩ := m
  have pp : 0 < T x := by unfold T Middle.next; omega
  exact ⟨2,by decide,persists pp n s,in_two p (h 0 size) r s⟩


-- Omit the pivot and the preceding position from any ordered sample.
theorem reserve (m : Many x (k+2)) (j : Nat) :
    ∃ f : Nat → Nat, (∀ i, i<k → Available x (f i) ∧ f i ≠ j ∧ f i + 1 ≠ j) ∧
      ∀ i u, i<u → u<k → f i < f u := by
  obtain ⟨g,ok,inc⟩ := m
  let f := fun i => if g i+1 < j then g i else g (i+2)
  refine ⟨f,?_,?_⟩
  · intro i ik
    have := inc i (i+1) (by omega) (by omega)
    have := inc (i+1) (i+2) (by omega) (by omega)
    unfold f
    split
    · exact ⟨ok i (by omega),by omega,by omega⟩
    · exact ⟨ok (i+2) (by omega),by omega,by omega⟩
  · intro i u iu uk
    have := inc i u iu (by omega)
    unfold f
    split <;> split
    · omega
    · exact inc i (u+2) (by omega) (by omega)
    · omega
    · exact inc (i+2) (u+2) (by omega) (by omega)

#print axioms prepare
#print axioms reserve
end DecimalRoots
