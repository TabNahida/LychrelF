import CrowdMove

/-!
A new constant block casts an exclusion interval in each preceding
width. Two new blocks cannot claim the same cell at different times.
-/
namespace DecimalCrowds
open DecimalRoots
open DecimalTypical (Frame)
set_option maxHeartbeats 2200000
variable {x l n t u i j a b s h k : Nat} {v : Nat → Frame → Nat}

def west (h : Nat) := 5*h/3+5
def east (h : Nat) := 2*h/3+2
def span (l : Nat) := (3*(l-10)+6)/7

theorem fit_span (size : 10 ≤ l) (small : h ≤ span l) :
    7*h+24 ≤ 3*l ∧ west h+east h ≤ l := by
  unfold west east span at *
  omega

theorem anchored (sl : Solid x a (l+1)) (room : a+l+4 ≤ W x) :
    ∃ c, Face.Strip c x (a+3) (W x-(a+l+1)) := by
  obtain ⟨z,f,d⟩ := sl
  refine ⟨decide (z=18),⟨by omega,by omega,?_⟩⟩
  intro i lo hi
  have e : Q x i = z := by
    rw [show i=a+(i-a) by omega]
    exact d _ (by omega)
  rw [Face.shade,e]
  rcases f with rfl|rfl <;> decide

theorem survives (cert : Gauge v) (p : 0 < x) (sl : Solid x a (l+1))
    (room : a+l+4 ≤ W x) (size : 10 ≤ l) (small : h ≤ span l)
    (age : W (O x t) ≤ W x+h) (lo : a+west h ≤ j) (hi : j+east h ≤ a+l) :
    Fixed (Q (O x t) j) := by
  obtain ⟨c,z⟩ := anchored sl room
  have bd := (fit_span size small).1
  obtain ⟨r,s,z',e,f⟩ := z.track cert p (t:=t) (by omega)
  have cap (i) : Face.price v c (O x t) i ≤ 6 :=
    cert.span _ _ (Middle.outer_pos ten (ow x t p)) (qb _ _) (Face.good _ _ _)
  have := cap r
  have := cap s
  have := (width_between x t).1
  unfold west at lo
  unfold east at hi
  have y := z'.all j (by omega) (by omega)
  rw [Face.shade] at y
  unfold Fixed
  split at y <;> omega

def Fresh (x l i : Nat) : Prop :=
  Bar (T x) i l ∧ Live x (i-l) (l+1)

def Shadow (x l h j : Nat) : Prop :=
  ∃ i, Fresh x l i ∧ j+west h ≤ i ∧ i+east h ≤ j+l

theorem conflict (cert : Gauge v) (p : 0 < x) (room : j+l+4 ≤ W x)
    (size : 10 ≤ l) (small : h ≤ span l) (age : W (O x t) ≤ W x+h)
    (sl : Solid x a (l+1)) (lo : a ≤ j) (hi : j ≤ a+l)
    (claim : Shadow (O x t) l h j) : False := by
  obtain ⟨i,⟨⟨b,w,_⟩,live⟩,u,v⟩ := claim
  have ok := (fit_span size small).2
  let m := max (a+west h) (i-l)
  have t1 : Fixed (Q (O x t) m) :=
    survives cert p sl (by omega) size small age (by unfold m; omega) (by unfold m; omega)
  exact apart t1 (live_at live (by unfold m; omega) (by unfold m; omega))

theorem noBlock (cert : Gauge v) (p : 0 < x) (room : j+l+4 ≤ W x)
    (size : 10 ≤ l) (small : h ≤ span l)
    (time : s ≤ t) (age : W (O x t) ≤ W (O x s)+h)
    (claim : Shadow (O x t) l h j) : Cold (O x s) j l := by
  have e : O x t = O (O x s) (t-s) := by
    have eq : O x (s+(t-s)) = O (O x s) (t-s) := VanLandingham.append_at ten rfl _
    rwa [show s+(t-s)=t by omega] at eq
  rw [e] at age claim
  have := (width_between x s).1
  rintro ⟨a,lo,hi,sl⟩
  exact conflict cert (ow x s p) (by omega) size small age sl lo hi claim

theorem separate (cert : Gauge v) (p : 0 < x) (room : j+l+4 ≤ W x)
    (size : 10 ≤ l) (small : h ≤ span l)
    (before : s < t) (age : W (O x t) ≤ W (O x s)+h)
    (first : Shadow (O x s) l k j) (last : Shadow (O x t) l h j) : False := by
  have e := laterWidth x (show s ≤ s+1 by omega)
  have blank := noBlock cert p room size small (show s+1 ≤ t by omega) (by omega) last
  obtain ⟨i,⟨⟨a,eq,sl⟩,_⟩,u,v⟩ := first
  rw [succ] at blank
  exact blank ⟨a,by omega,by omega,sl⟩

#print axioms separate
end DecimalCrowds
