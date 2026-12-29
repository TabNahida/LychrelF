import SignalBoxes

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {r t₂ u₁ u₂ v₁ v₂ z : Int} {i j e f : Nat}

open DecimalStrip (Gate Cell)
variable {l g : Nat → Gate} {o p : Gate}

def inputSum (x : Nat → Int) := (primitiveRow x + A - 1)/A
def outputSum (x : Nat → Int) := (A*inputSum x - primitiveRow x)/B

def passesBlock (l g : Nat → Gate) :=
  let x := payload block l g
  let a := inputSum x
  let b := outputSum x
  0≤b ∧ b≤18 ∧ A*a-B*b=primitiveRow x ∧
    (∃ s t, 2∣a-s ∧ Net 8 block x s t) ∧ box block l g a

theorem last_limits (h : legal w l g a b) (r : 0≤a ∧ a≤18) : 0≤b ∧ b≤18 := by
  induction w generalizing l g a with
  | nil => unfold legal at h; rwa [←h]
  | cons d w ih =>
    obtain ⟨c,⟨q,h,x,⟨_,m,n,_,_⟩,_,e⟩,t⟩ := h
    exact ih t (by omega)

/-- Each given pair of side histories has at most one pair of endpoints.
The bounds and open mod-eight test also decide sufficiency. -/
theorem projection_test : legal block l g a b ↔
    a=inputSum (payload block l g) ∧ b=outputSum (payload block l g) ∧ passesBlock l g := by
  have e := legal_test (l:=l) (g:=g) (a:=a) (b:=b) block_safe.modes
  constructor
  · intro h
    obtain ⟨c,y⟩ := e.mp h
    have r := last_limits h (show 0≤a ∧ a≤18 from
        ⟨c.1.1,c.1.2.1⟩)
    obtain ⟨p,t⟩ := block_exact.mp y
    obtain ⟨u,v⟩ := primitive_reading p r.1 r.2
    change a=inputSum (payload block l g) at u
    rw [u] at v
    change b=outputSum (payload block l g) at v
    refine ⟨u,v,?_⟩
    unfold passesBlock
    dsimp only
    rw [←u,←v]
    exact ⟨r.1,r.2,p,t,c⟩
  rintro ⟨u,v,y⟩
  obtain ⟨_,_,p,t,f⟩ := y
  apply e.mpr
  rw [u,v]
  exact ⟨f,block_exact.mpr ⟨p,t⟩⟩

/-- One-sided infinite inputs. Only the growth pattern repeats, no
periodic endpoint or periodic gate history is assumed. -/
theorem infinite_columns (u v : Nat → Nat → Gate) :
    (∃ z : Nat → Int, ∀ i, legal block (u i) (v i) (z i) (z (i+1))) ↔
    ∀ i, passesBlock (u i) (v i) ∧
      outputSum (payload block (u i) (v i)) = inputSum (payload block (u (i+1)) (v (i+1))) := by
  constructor
  · rintro ⟨z,h⟩ i
    obtain ⟨_,p,t⟩ := projection_test.mp (h i)
    exact ⟨t,p.symm.trans (projection_test.mp (h (i+1))).1⟩
  intro p
  exact ⟨fun i => inputSum (payload block (u i) (v i)),
    fun i => projection_test.mpr ⟨rfl,(p i).2.symm,(p i).1⟩⟩

theorem unique_series (u v : Nat → Nat → Gate)
    (p : ∀ i, legal block (u i) (v i) (x i) (x (i+1)))
    (t : ∀ i, legal block (u i) (v i) (y i) (y (i+1))) : x=y := by
  funext i
  exact (projection_test.mp (p i)).1.trans (projection_test.mp (t i)).1.symm

end DecimalSignal
