import DecimalResidues

/-! From bi-infinite digit columns to the four-layer obstruction. -/
namespace FourPhase.Tape
variable (r : Tape) (t : Int) {g : Nat}

def cut (t : Int) (j : Nat) : Cut :=
  ⟨r.c t j,r.h t j,r.c (t+1) j,r.h (t+1) j,r.c (t+2) j,r.h (t+2) j,
   r.c (t+3) j,r.y (t+4) j + 1 - r.h (t+3) j⟩

def strip (t : Int) (j : Nat) : Stream := fun k => r.cut (t+4*k) j
def q (t : Int) (j : Nat) := r.x t j + r.y t j

theorem ordinary (j : Nat) (z : r.bit t = 0) :
    Same (r.c t j) (r.h t j) (r.c t (j+1)) (r.h t (j+1)) (r.q t j) (r.q (t+1) j) := by
  have b := r.bits t j
  have d := r.digits t j
  have a := r.digits (t+1) j
  have h := r.high t j
  unfold bit at z
  rw [z,Nat.add_zero] at h
  exact ⟨b.1,b.2,by unfold q; omega,_,_,a.1,a.2,r.low t j,h,rfl⟩

theorem overflow (j : Nat) (z : r.bit t = 1) :
    Last (r.c t j) (r.y (t+1) j + 1 - r.h t j) (r.c t (j+1))
      (r.y (t+1) (j+1) + 1 - r.h t (j+1)) (r.q t j) (r.q (t+1) j) := by
  have b := r.bits t j
  have c := r.bits t (j+1)
  have d := r.digits t j
  have a := r.digits (t+1) j
  have h := r.high t j
  unfold bit at z
  rw [z] at h
  exact ⟨b.1,by unfold q; omega,r.h t j,_,_,b.2,a.1,a.2,r.low t j,by unfold q; omega,by omega,rfl⟩

theorem to_layer (z : r.Cycle (4*g) g) (e : r.height t = 0) (j : Nat) :
    Layer (r.strip t j) (r.strip t (j+1)) := by
  refine ⟨fun k => r.q (t+4*k) j,fun k => ?_⟩
  let s := t+4*k
  obtain ⟨u,v,w,h⟩ := r.gaps t z e k
  have b := r.ordinary (s+1) j v
  have c := r.ordinary (s+2) j w
  have d := r.overflow (s+3) j h
  rw [show s+1+1 = s+2 by omega] at b
  rw [show s+2+1 = s+3 by omega] at c
  rw [show s+3+1 = s+4 by omega] at d
  dsimp only
  rw [show t+4*(k+1) = s+4 by omega]
  exact ⟨_,_,_,r.ordinary s j u,b,c,d⟩

theorem to_path (z : r.Cycle (4*g) g) (e : r.height t = 0) (j : Nat) :
    Path j (flat outside) (r.strip t j) := by
  induction j with
  | zero =>
    rw [Path]
    funext k
    let s := t+4*k
    obtain ⟨u,v,w,h⟩ := r.gaps t z e k
    have y : r.y (s+4) 0 = 1 := by
      rw [show s+4 = (s+3)+1 by omega]
      exact r.inserted _ h
    change outside = r.cut s 0
    unfold bit at u v w h
    unfold s at *
    simp [outside,cut,(r.first _).1,u,v,w,h,y]
  | succ n ih => exact ⟨_,ih,r.to_layer t z e n⟩

theorem alternating_next (z : r.Cycle (4*g) g) (ng : g%9 ≠ 0) :
    r.d (t+1) = 9-r.d t := by
  have := r.advance t
  have := r.alternating t z ng
  omega

theorem alternating_four (z : r.Cycle (4*g) g) (ng : g%9 ≠ 0) :
    r.d (t+1) = 9-r.d t ∧ r.d (t+2) = r.d t ∧
      r.d (t+3) = 9-r.d t ∧ r.d (t+4) = r.d t := by
  have a := r.alternating_next t z ng
  have b := r.alternating_next (t+1) z ng
  have c := r.alternating_next (t+2) z ng
  have d := r.alternating_next (t+3) z ng
  rw [show t+1+1=t+2 by omega] at b
  rw [show t+2+1=t+3 by omega] at c
  rw [show t+3+1=t+4 by omega] at d
  have := r.limit t
  omega

theorem to_stable (z : r.Cycle (4*g) g) (ng : g%9 ≠ 0) :
    r.strip t r.K = flat three ∨ r.strip t r.K = flat six := by
  have invariant (k : Int) : r.cut (t+4*k) r.K = if r.d t = 3 then three else six := by
    let s := t+4*k
    have root : r.d s = r.d t := shifts t (fun u => (r.alternating_four u z ng).2.2.2) k
    change r.cut s r.K = _
    obtain ⟨a,b,c,d⟩ := r.alternating_four s z ng
    have stable (u : Int) := r.steady u (Nat.le_refl _)
    rw [cut,(stable s).1,(stable s).2.1,(stable (s+1)).1,(stable (s+1)).2.1,
      (stable (s+2)).1,(stable (s+2)).2.1,(stable (s+3)).1,(stable (s+3)).2.1,
      (r.middle (s+4) r.K (by unfold K; omega)).2,a,b,c,d,root]
    rcases r.alternating t z ng with h|h <;> rw [h] <;> rfl
  by_cases h : r.d t = 3
  · exact Or.inl (funext fun k => (invariant k).trans (ite_eq_left h))
  · exact Or.inr (funext fun k => (invariant k).trans (ite_eq_right h))

/-- Growth by exactly one digit every four steps on average in this
    model requires a multiple of nine over the entire return. -/
theorem quarter (z : r.Cycle (4*g) g) : g % 9 = 0 := by
  apply Classical.byContradiction
  intro ng
  obtain ⟨s,h⟩ := r.origin z
  have path := r.to_path s z h r.K
  rcases r.to_stable s z ng with e|e
  · rw [e] at path
    exact (no_entry r.K).1 path
  · rw [e] at path
    exact (no_entry r.K).2 path

theorem period48 : ¬ r.Cycle 48 12 :=
  fun z => (by decide : 12%9 ≠ 0) (r.quarter (g:=12) z)

#print axioms FourPhase.Tape.to_layer
#print axioms FourPhase.Tape.to_path
#print axioms FourPhase.Tape.to_stable
#print axioms FourPhase.Tape.quarter
#print axioms FourPhase.Tape.period48
end FourPhase.Tape
