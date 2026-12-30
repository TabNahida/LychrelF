import SeamReturn
import SeamBook
import SeamProject

namespace DecimalSeam
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

/-- Upper bound for every rotation, with no assumption on the ends or
on the digits between them. The cut depth is arbitrary but fixed. -/
theorem ceiling (a : 0<x) (h : copies x j p n) : n≤bound p := by
  apply Classical.byContradiction
  intro b
  have l : round p+84≤n := by unfold bound at b; omega
  have e : (p+round p)%53=47%53 := by unfold round; omega
  exact impossible (DecimalStrip.pos a _) j (shift h e l)

theorem sharp (p n : Nat) :
    (∃ x j, 0<x ∧ copies x j p n) ↔ n≤bound p := by
  constructor
  · rintro ⟨_,_,a,b⟩
    exact ceiling a b
  intro h
  obtain ⟨a,b,_⟩ := reach p
  exact ⟨_,_,a,fun t ht => b t (by omega)⟩

theorem lengths :
    bound 0=130 ∧ bound 47=83 ∧ bound 48=135 ∧
    ∀ p, 83≤bound p ∧ bound p≤135 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro p
  unfold bound round
  omega

theorem finite (a : 0<x) (j p : Nat) :
    ∃ t, t≤bound p ∧ ¬atCut (O x t) j (code (p+t)) := by
  apply Classical.byContradiction
  intro e
  have h : copies x j p (bound p+1) := by
    intro t r
    exact Classical.byContradiction (fun b => e ⟨t,by omega,b⟩)
  have := ceiling a h
  omega

end DecimalSeam
