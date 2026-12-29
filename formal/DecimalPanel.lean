import PanelOrbit
import PositiveSteps

namespace DecimalPanel
open DecimalStrip (Gate Cell ten W cut factor O)
set_option maxHeartbeats 1500000
variable {x y i j k n a b c f h l t u v : Nat}

open Middle (pair high low next upper lower)
variable {d : Nat} {G : Nat → Gate} {p : Nat → Nat}

open DecimalSignal (Aligned Calm prefix_eq)

theorem palindrome (pos : 0<x) :
    next 10 x=Ordinary.rev 10 (next 10 x) ↔ ∀ j, j≤W x → Calm x j := by
  rw [prefix_eq pos (Nat.le_refl _),Ordinary.palindrome ten]
  constructor
  · exact fun e j _ => congrArg (fun w => Middle.atPos w j) e.symm
  intro p
  have a (j : Nat) (h : j<W (next 10 x)) :
      high ten (next 10 x) j=low ten (next 10 x) j := by
    by_cases e : j<W x
    · exact p j e
    have z := Middle.length_step ten x
    have r : W (next 10 x)=W x+1 := by unfold W at *; omega
    have m : high ten (next 10 x) j=low ten (next 10 x) (W (next 10 x)-1-j) :=
      Middle.reflected _ h
    have t : high ten (next 10 x) 0=low ten (next 10 x) (W (next 10 x)-1-0) :=
      Middle.reflected _ (show 0<W (next 10 x) by omega)
    rw [show W (next 10 x)-1-j=0 by omega] at m
    rw [show W (next 10 x)-1-0=j by omega] at t
    exact m.trans ((p 0 (Middle.width_pos ten pos)).symm.trans t)
  apply List.ext_getElem (by simp)
  intro j h k
  apply Fin.ext
  have r := (a j h).symm
  simp only [low,high,Middle.atPos,List.getElem?_eq_getElem h,List.getElem?_eq_getElem k,
    Option.map_some,Option.getD_some] at r
  exact r

/-- The boundary witnessing a non-palindrome may move independently in every row. -/
def marked (S : Chart) (i : Nat) :=
  ∃ j, j≤S.width i ∧ ¬Aligned (S.step i) (S.boundary i j)

theorem real_mark (pos : 0<x) (S : Chart) (e : Coherent x S) (i : Nat) :
    marked S i ↔ O x (i+1)≠Ordinary.rev 10 (O x (i+1)) := by
  obtain ⟨w,f,c⟩ := same pos S e i
  change marked S i ↔ next 10 (O x i)≠Ordinary.rev 10 (next 10 (O x i))
  rw [ne_eq,palindrome (DecimalStrip.pos pos i)]
  constructor
  · rintro ⟨j,h,a⟩ p
    rw [f,c j h] at a
    exact a (p j (by rwa [←w]))
  intro h
  apply Classical.byContradiction
  intro q
  apply h
  intro j r
  have k : j≤S.width i := by rwa [w]
  apply Classical.byContradiction
  intro y
  exact q ⟨j,k,by rw [f,c j k]; exact y⟩

/-- Exact local criterion for unbounded positive time. This does not exhibit
a chart marked in every row for any particular initial integer. -/
theorem positive_steps :
    VanLandingham.Lychrel 10 x ↔
      0<x ∧ ∃ S, Coherent x S ∧ ∀ i, marked S i := by
  constructor
  · rintro ⟨p,t⟩
    exact ⟨p,natural x,complete p,fun i => (real_mark p _ (complete p) i).mpr
      (t _ (Nat.succ_pos _))⟩
  rintro ⟨p,S,e,t⟩
  refine ⟨p,?_⟩
  rintro (_|i) h
  · omega
  exact (real_mark p S e i).mp (t i)

theorem strict_steps :
    Coded.Lychrel ten x ↔
      (0<x ∧ ∃ S, Coherent x S ∧ ∀ i, marked S i) ∧ x≠Ordinary.rev 10 x := by
  rw [VanLandingham.strict_iff,positive_steps]

end DecimalPanel
