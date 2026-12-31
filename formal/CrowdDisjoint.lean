import CrowdBook

/-! The persistence witness continues from the output of the first
birth. Its remaining cone meets any later all-active source claiming
the same column in the same width. -/
namespace DecimalLifespan
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 3000000
variable {x n t l r i j k a b h s d u K m : Nat} {v : Nat → Frame → Nat}

theorem distance (pos : 0<h) (hi : b≤R k) (g : u+d+h≤b) :
    west u≤k+pad h ∧ west u+west d≤pad h+west b ∧
    pad h+east d≤10+east b := by
  unfold R at hi
  unfold pad east west
  split <;> omega

theorem blocks (cert : Gauge v) (p : 0<x) (room : a+(10+k)+4≤W x)
    (pos : 0<h) (hi : b≤R k) (d₀ : h+delay r+j=R k)
    (age : W (O x t)+h≤W x+b)
    (pending : Pending v x (10+r) j i) (loc : a=placeAt h r j i)
    (claim : Shadow (O x t) l b a) : False := by
  have e := (norm pending.1).2
  have ir : 10+r≤i-j := by obtain ⟨q,z,_⟩ := e.1; omega
  obtain ⟨s,y,st,c,le,z,price⟩ := pending.2 t
  obtain ⟨f,fy,solid⟩ := z.1
  let u := W (O x s)-W x
  let d := W (O x t)-W (O x s)
  have wy := (width_between x s).1
  have wt := laterWidth x st
  have sd : d≤span (10+r) := by
    rw [delayed]
    unfold d
    rcases c with rfl|he <;> omega
  obtain ⟨w₁,w₂,w₃⟩ := distance pos hi (show u+d+h≤b by unfold u d; omega)
  have step := (meter_range cert p ir).1
  have last := (meter_range (j:=y) cert (ow x s p) (show 10+r≤y by omega)).2
  have pos' : y≤i-j+west u := by unfold west u; omega
  unfold placeAt at loc
  have room' : f+(10+r)+4≤W (O x s) := by omega
  have ok := (fit_span (by omega : 10≤10+r) sd).2
  obtain ⟨m,⟨⟨q,g,_⟩,live⟩,w,v'⟩ := claim
  let n' := max (f+west d) (m-l)
  have target : O (O x s) (t-s)=O x t := by
    have eq : O x (s+(t-s))=O (O x s) (t-s) := VanLandingham.append_at ten rfl _
    rw [show s+(t-s)=t by omega] at eq
    exact eq.symm
  have f₀ : Fixed (Q (O x t) n') := by
    rw [←target]
    exact survives cert (ow x s p) solid room' (by omega) sd
      (by rw [target]; unfold d; omega) (by unfold n'; omega) (by unfold n'; omega)
  exact apart f₀ (live_at live (by unfold n'; omega) (by unfold n'; omega))

theorem disjoint (cert : Gauge v) (p : 0<x) (room : a+(10+k)+4≤W x)
    (pos : 0<h) (hi : b≤R k) (before : s<t) (age : W (O x t)+h=W (O x s)+b)
    (f : Claim v (O x s) n k h a) (g : Claim v (O x t) n k b a) : False := by
  have step := laterWidth x (show s ≤ s+1 by omega)
  have base := (width_between x (s+1)).1
  have order := laterWidth x (show s≤t by omega)
  have eq : O (O x (s+1)) (t-(s+1))=O x t := by
    have z : O x (s+1+(t-(s+1)))=O (O x (s+1)) (t-(s+1)) :=
      VanLandingham.append_at ten rfl _
    rw [show s+1+(t-(s+1))=t by omega] at z
    exact z.symm
  obtain ⟨l,other⟩ := source (by omega) hi g
  rw [←eq] at other
  rcases f with ⟨⟨c,z,solid⟩,_⟩|⟨r,j,i,d,⟨⟨_,pending⟩,_⟩,loc⟩
  · rw [←succ] at solid
    have q : b≤span (10+k) := by unfold R at hi; unfold span; omega
    have q' := (fit_span (by omega : 10≤10+k) (show h≤span (10+k) by omega)).2
    exact mixed cert (ow x (s+1) p) (by omega) (by omega) q (by rw [eq]; omega)
      (Nat.le_refl _) solid (by omega) (by omega) other
  rw [←succ] at pending
  exact blocks cert (ow x (s+1) p) (by omega) pos hi d (by rw [eq]; omega) pending loc other

#print axioms disjoint
end DecimalLifespan
