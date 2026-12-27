import SlowMeeting

/-! Three consecutive maximal delays force a boundary in every radix 2^r. -/
namespace Slow
open Middle Coded Shift PowerRoots
set_option maxHeartbeats 2500000
variable {b x r y j : Nat} {hb : 1<b}

theorem Held.unit (h : Held hb x r) (pow : 2^r=b) (p : 0<x) :
    high hb x 0=1 ∧ low hb x 0=0 := by
  have e := (h.first p).2
  have u := leading hb p
  rw [pow] at e
  have c := (col hb (n:=atTime b x r) (nonempty hb (pos p r))).1
  have a : high hb x 0+low hb x 0 ≤ 1 := by
    apply Classical.byContradiction;intro bad
    have m := Nat.mul_le_mul_left b (show 2≤high hb x 0+low hb x 0 by omega)
    rw [Nat.mul_two] at m
    omega
  omega

theorem Held.second (h : Held hb x r) (pow : 2^r=b) (w : 1<width hb x)
    (g : Held hb (atTime b x (r+1)) r) :
    high hb x 1+low hb x 1≤1 ∧
      (0<high hb x 1+low hb x 1 →
        2≤high hb (atTime b x (r+1)) 1+low hb (atTime b x (r+1)) 1) := by
  have p := positive hb (n:=x) (by omega)
  have a := (g.unit pow (pos p _)).2
  obtain ⟨u,v,d⟩ := h.outer pow p a
  obtain ⟨i,j⟩ := h.first p
  have t := h.pre p w
  have e := t.total
  rw [pow,d,(t.stuck d).1 i,i] at e
  simp only [Nat.add_zero,Nat.mul_zero] at e
  rw [pow,u,v,d] at j
  simp only [Nat.add_zero,Nat.mul_one] at j
  have w' : 1<width hb (atTime b x r) := by
    rw [show width hb (atTime b x r)=_ from h];exact w
  have c := col hb (n:=atTime b x r) w'
  constructor
  · apply Classical.byContradiction;intro bad
    have m := Nat.mul_le_mul_left b (show 2≤high hb x 1+low hb x 1 by omega)
    rw [Nat.mul_two] at m
    unfold Col at c;omega
  · intro z
    have m := Nat.le_mul_of_pos_right b z
    have f := col hb (n:=atTime b x r) (nonempty hb (pos p r))
    rw [finalCarry hb (pos p r) a] at f
    have k : lower hb (atTime b x r) 0=0 := rfl
    change low hb (next b (atTime b x r)) 0=0 at a
    change 2≤high hb (next b (atTime b x r)) 1+low hb (next b (atTime b x r)) 1
    simp only [Nat.zero_add] at f
    unfold Col at c f
    omega

theorem three (h : Held hb x r) (pow : 2^r=b) (w : 1<width hb x)
    (g : Held hb (atTime b x (r+1)) r)
    (k : Held hb (atTime b (atTime b x (r+1)) (r+1)) r) : At hb x 0 := by
  have p := positive hb (n:=x) (by omega)
  have a := h.unit pow p
  have z := (h.second pow w g).2
  have t := (g.second pow (Nat.lt_of_lt_of_le w (mono hb x (Nat.zero_le _))) k).1
  unfold At
  omega

def Regime (hb : 1<b) (r x : Nat) :=
  4≤width hb x ∧ ∀ j, Held hb (sample b r x j) r

theorem later (b r x j : Nat) :
    sample b r x (j+1) = atTime b (sample b r x j) (r+1) := by
  unfold sample;rw [Nat.succ_mul,sum]

theorem Regime.outer (a : Regime hb r x) (pow : 2^r=b) (j : Nat) :
    At hb (sample b r x j) 0 := by
  have w := Nat.le_trans a.1 (mono hb x (Nat.zero_le (j*(r+1))))
  have v := a.2 (j+1)
  have u := a.2 (j+2)
  rw [later] at v
  rw [later,later b r x j] at u
  exact three (a.2 j) pow (by unfold sample;omega) v u

theorem Regime.round (a : Regime hb r x) (pow : 2^r=b) (j : Nat) :
    Round hb (sample b r x j) r := by
  have z := a.outer pow (j+1)
  rw [later] at z
  exact ⟨a.2 j,z.2.1,z.2.2.2⟩

theorem Regime.size (a : Regime hb r x) (pow : 2^r=b) (j : Nat) :
    width hb (sample b r x j)=width hb x+j := by
  induction j with
  | zero => simp [sample,atTime,Ordinary.orbit]
  | succ j ih =>
    have w := a.1
    rw [later,(a.round pow j).widths (by omega),ih,Nat.add_assoc]

theorem Regime.strict (a : Regime hb r x) (pow : 2^r=b) : Lychrel hb x := by
  have w := a.1
  refine ⟨positive hb (by omega),?_⟩
  intro t
  let j := t/(r+1)
  let i := t%(r+1)
  have e : t = j*(r+1)+i := by
    unfold j i;rw [Nat.mul_comm];exact (Nat.div_add_mod t (r+1)).symm
  have d : i≤r := by unfold i;have := Nat.mod_lt t (by omega : 0<r+1);omega
  let y := atTime b (sample b r x j) i
  have l : 4≤width hb (sample b r x j) := by rw [a.size pow];exact Nat.le_trans w (Nat.le_add_right _ _)
  have f : 4≤width hb y := Nat.le_trans l (mono hb _ (Nat.zero_le i))
  obtain ⟨u,v⟩ := present ((a.round pow j).atStep pow (by omega) d) f
  have q := v.info hb 0
  dsimp only at q
  rw [v.eq] at q
  rw [← Ordinary.orbit_eq hb]
  change digits hb (atTime b x t) ≠ (digits hb (atTime b x t)).reverse
  rw [e,sum]
  exact q.2.2.1

theorem Test.regime (a : Test hb r j x) (pow : 2^r=b) : Regime hb r x := by
  refine ⟨a.1,fun k => ?_⟩
  have w := a.phase pow k
  have z := a.phase pow (k+1)
  rw [later] at z
  have p := positive hb (n:=sample b r x k) (by rw [w.1];have := a.1;omega)
  have g := (grows hb _ (pos (b:=b) p r)).1
  rw [finalCarry hb (pos p r) z.2.2.1] at g
  change width hb (atTime b (sample b r x k) (r+1))=_ at g
  unfold Held
  omega

#print axioms three
#print axioms Regime.strict
end Slow
