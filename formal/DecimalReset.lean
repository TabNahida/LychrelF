import ResetAnchor
import ResetTight

namespace DecimalReset
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (neutral)
set_option maxHeartbeats 2400000
variable {d b i j k u v x y q r p z h l m n t : Nat}


open Middle (pair high low next)
open DecimalSignal (At)

/-- The paired sum is nine, with a prescribed splitting. -/
theorem split (e : At x j) (a : cut x k=cut x j) (h : pair ten x k=9)
    (r : k<W x) :
    high ten (next 10 x) k=9*(cut x j).c ∧ low ten (next 10 x) k=9-9*(cut x j).c := by
  obtain ⟨b,v,u⟩ := e
  have f := DecimalStrip.at_cell r
  rw [a,u,h] at f
  have g := (DecimalSignal.advance (DecimalStrip.factor_cases _) v (DecimalStrip.valid _ _) f).1
  rw [g] at f
  rw [u]
  obtain ⟨_,_,_,m,n⟩ := f
  rcases DecimalStrip.factor_cases x with z|z <;> simp only [z,neutral] at * <;> omega

theorem ray (p : 0<x) (l : ∀ u, At (O x u) j)
    (often : ∀ t, ∃ i, t≤i ∧ Trigger x j i) (m : Nat) :
    ∃ t, ∀ u, t≤u →
      high ten (O x (u+1)) (j+m) = 9*(K x j u).c ∧
      low ten (O x (u+1)) (j+m) = 9-9*(K x j u).c := by
  obtain ⟨v,a,h⟩ := spreading p l often m
  refine ⟨v+6*(j+m+2),fun u g => ?_⟩
  have r : j+m+2≤W (O x u) := enough (i:=u) p (by omega) (by omega)
  have lt : j+m<W (O x u) := by omega
  exact split (l u) (a u (by omega)) (h u (by omega)) lt

/-- One period works for the actual digits at every fixed depth.
The settling time can depend on the depth. -/
theorem common_period (p : 0<x) (a : j≤W x) (l : ∀ u, At (O x u) j)
    (often : ∀ t, ∃ i, t≤i ∧ Trigger x j i) :
    ∃ d, 0<d ∧ d≤19^j ∧ ∀ m, ∃ t, ∀ u, t≤u →
      high ten (O x (u+1)) m = high ten (O x (u+d+1)) m ∧
      low ten (O x (u+1)) m = low ten (O x (u+d+1)) m := by
  obtain ⟨i,k,w,r,h⟩ := periodic p a l
  refine ⟨k-i,by omega,by omega,fun m => ?_⟩
  have back (u : Nat) (g : i≤u) :
      Same j (O x u) (O x (u+(k-i))) ∧ K x j u=K x j (u+(k-i)) := by
    have e := h (u-i)
    rw [show i+(u-i)=u by omega,show k+(u-i)=u+(k-i) by omega] at e
    exact ⟨e.1,e.2.2⟩
  by_cases s : m<j
  · refine ⟨i,fun u g => ?_⟩
    have eq := (back u g).1
    have e := decided (DecimalStrip.pos p u) (DecimalStrip.pos p (u+(k-i)))
      (Nat.le_trans a (DecimalStrip.room p _)) (Nat.le_trans a (DecimalStrip.room p _))
      (l _) (l _) eq
    exact ⟨recover e.2 m s,eq.units.2 m s⟩
  obtain ⟨v,y⟩ := ray p l often (m-j)
  rw [show j+(m-j)=m by omega] at y
  refine ⟨v+i,fun u g => ?_⟩
  have b := y u (by omega)
  have c := y (u+(k-i)) (by omega)
  rw [(back u (by omega)).2] at b
  exact ⟨b.1.trans c.1.symm,b.2.trans c.2.symm⟩

end DecimalReset
