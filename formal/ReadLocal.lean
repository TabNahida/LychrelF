import ReadSearch

namespace DecimalSeventeen
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (At neutral)
open Middle (pair next)
set_option maxHeartbeats 3000000
set_option maxRecDepth 131072
variable {n x y j k t m r i b a p q h l u v d z s w : Nat}

open DecimalReset (Step)

theorem onSide (s : Step d b q r x y) (c : b≤1) (a : q≠9) (f : d=1 ∨ d=10) :
    (b=1 ∧ q<9) ∨ (b=0 ∧ 9<q) := by
  obtain ⟨g,e,⟨_,_⟩,_,_,_,_,_,⟨_,_,_,h,l⟩,_,_,_⟩ := s
  rcases f with rfl|rfl <;> simp only [neutral] at h l <;> omega

theorem along (s : Step 1 b q r x y) (c : b≤1) (a : q≠9) (u : Has m r) :
    ∃ i≤1, x=stay q i ∧ Has (flat i (q/10) m) y := by
  have w := onSide s c a (.inl rfl)
  obtain ⟨g,e,⟨ga,gc⟩,k,_,_,_,_,⟨_,_,_,h,l⟩,j,X,Y⟩ := s
  simp only [neutral] at h l
  have v : g=⟨1-(1-g.a),q/10⟩ := by
    cases g
    simp only [Gate.mk.injEq]
    dsimp only at ga gc h l
    omega
  refine ⟨1-g.a,by omega,by unfold stay;omega,?_⟩
  rw [Y]
  exact blockGood k (by omega) (by omega) u (v ▸ j)

theorem across (s : Step 10 b q r x y) (c : b≤1) (a : q≠9) (u : Has m r) :
    x=jump q ∧ Has (gain (q%10) (q/10) m) y := by
  have w := onSide s c a (.inr rfl)
  obtain ⟨g,e,⟨ga,gc⟩,k,h',_,_,_,⟨_,_,_,h,l⟩,j,X,Y⟩ := s
  simp only [neutral] at h l
  have e' : h'=9*b := by rcases w with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have e'' : q/10=1-b := by omega
  have v : g=⟨q%10+1,q/10⟩ := by
    cases g
    simp only [Gate.mk.injEq]
    dsimp only at ga gc h l
    omega
  rw [Y]
  exact ⟨by unfold jump;omega,gainGood k (by omega) u (v ▸ j)⟩

theorem jump_less (a : q<r) (b : r<9 ∨ 9<q) (c : r≤18) : jump q<jump r := by
  unfold jump
  omega

theorem stay_less (a : q<r) (b : r<9 ∨ 9<q) (c : r≤18) (e : i≤1) (f : j≤1) :
    stay q i<stay r j := by
  unfold stay
  omega

end DecimalSeventeen
