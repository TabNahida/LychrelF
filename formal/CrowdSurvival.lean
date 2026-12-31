import CrowdReach

/-! A surviving run excludes an approaching birth before the usual
fixed-width bound would see it. It suffices to overestimate survival
by following the motion of the first occupied column. -/
namespace DecimalRenewal
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
set_option maxHeartbeats 2000000
variable {x n t l r i j k a b h s d u : Nat} {v : Nat → Frame → Nat}

/-- Up to each requested time there is still a tip, or the specified
number of gains has already been seen with such a tip. -/
def Persists (v : Nat → Frame → Nat) (x r i d : Nat) :=
  ∀ t, ∃ s j, s≤t ∧ (s=t ∨ W x + d ≤ W (O x s)) ∧ i≤j ∧ tip (O x s) r j ∧
    meter v (O x s) r j ≤ meter v x r i + 5*(W (O x s)-W x)

/-- The budget l sets the time horizon. A mark may come from a window
of a different length if both margins reach the cell. -/
def Marked (x l i : Nat) :=
  ∃ t h, 0<h ∧ h≤span l ∧ W (O x t)=W x+h ∧ ∃ m, Shadow (O x t) m h i

theorem current (alive : tip x r i) : Persists v x r i 0 := by
  intro t
  exact ⟨0,i,by omega,Or.inr (Nat.le_refl _),Nat.le_refl _,alive,Nat.le_add_right _ _⟩

theorem prepend (cert : Gauge v) (p : 0<x) (space : i+4≤W x) (size : 10≤r)
    (old : tip x r i) (new : tip (T x) r j) (lo : i+E x≤j) (hi : j≤i+1)
    (next : Persists v (T x) r j d) : Persists v x r i (d+E x) := by
  have step := move cert p space size old new lo hi
  rintro (_|t)
  · exact ⟨0,i,by omega,Or.inl rfl,Nat.le_refl _,old,Nat.le_add_right _ _⟩
  obtain ⟨s,b,st,age,loc,occ,cost⟩ := next t
  have w := plus _ p
  have y : O x (s+1) = O (T x) s := by
    rw [Nat.add_comm]
    exact VanLandingham.append_at ten rfl s
  refine ⟨s+1,b,by omega,?_,by omega,?_,?_⟩
  · rw [y]; omega
  · rwa [y]
  · rw [y]
    have := (width_between (T x) s).1
    omega

/-- The obstructing run and the all-active source need not have equal
lengths. Only the first length controls how far it can persist. -/
theorem mixed (cert : Gauge v) (p : 0<x) (room : i+l+4≤W x) (size : 10≤l)
    (small : d≤span l) (age : W (O x t)≤W x+d) (dh : d≤h)
    (old : Solid x a (l+1)) (lo : a≤i) (hi : i≤a+l)
    (claim : Shadow (O x t) r h i) : False := by
  obtain ⟨b,⟨⟨u,g,_⟩,live⟩,e,f⟩ := claim
  have m := (fit_span size small).2
  have s : west d ≤ west h := by unfold west; omega
  have z : east d ≤ east h := by unfold east; omega
  let c := max (a+west d) (b-r)
  have alive : Fixed (Q (O x t) c) :=
    survives cert p old (by omega) size small age (by unfold c; omega) (by unfold c; omega)
  exact apart alive (live_at live (by unfold c; omega) (by unfold c; omega))

theorem closed (cert : Gauge v) (p : 0<x) (room : i+l+4 ≤ W x) (size : 10≤l)
    (z : Marked x l i) : hole x l i := by
  obtain ⟨t,h,_,b,w,r,g⟩ := z
  apply cold_short
  rintro ⟨a,lo,hi,old⟩
  exact mixed cert p room size b (Nat.le_of_eq w) (Nat.le_refl h) old lo hi g

/-- Only the last span(l)-span(r) gains of the life of a run above
level r can pay for a marked cell of that level. -/
theorem excludes (cert : Gauge v) (p : 0<x) (room : i+l+4 ≤ W x)
    (big : 10≤l) (size : 10≤r) (e : tip x r i) (z : Marked x l i)
    (alive : Persists v x r i (span l-span r)) : False := by
  obtain ⟨t,h,hp,hb,age,m,u,⟨⟨b,f,_⟩,live⟩,u₁,u₂⟩ := z
  obtain ⟨s,j,st,c,ij,g,price⟩ := alive t
  obtain ⟨a,ja,solid⟩ := g.1
  have ir : r≤i := by obtain ⟨a,ax,_⟩ := e.1; omega
  have wy := (width_between x s).1
  have wt := laterWidth x st
  have step := (meter_range cert p ir).1
  have last := (meter_range (j:=j) cert (ow x s p) (show r≤j by omega)).2
  have pos : j≤i+west h := by unfold west; omega
  have fit := (fit_span big hb).2
  let d := W (O x t)-W (O x s)
  have bound : d≤span r := by
    rcases c with rfl|e
    · unfold d; omega
    · unfold d; omega
  have room' : a+r+4≤W (O x s) := by omega
  have ok := (fit_span size bound).2
  have lim : east d≤east h := by unfold east d; omega
  let v' := max (a+west d) (u-m)
  have target : O (O x s) (t-s)=O x t := by
    have eq : O x (s+(t-s))=O (O x s) (t-s) := VanLandingham.append_at ten rfl _
    rw [show s+(t-s)=t by omega] at eq
    exact eq.symm
  have f₀ : Fixed (Q (O x t) v') := by
    rw [←target]
    exact survives cert (ow x s p) solid room' size bound
      (by rw [target]; unfold d; omega) (by unfold v'; omega) (by unfold v'; omega)
  exact apart f₀ (live_at live (by unfold v'; omega) (by unfold v'; omega))

#print axioms excludes

end DecimalRenewal
