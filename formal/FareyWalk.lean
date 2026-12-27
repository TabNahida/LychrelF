import FareyEight

/-! Correctness and completeness of the paired and partial third walks. -/
namespace Ribbon.Farey.Alt
open Overlap
set_option maxHeartbeats 6000000

abbrev Path := Nat → State
variable {a b i j k n r s t x y u v m : Nat} {p q h f g z : State}
    {P Q T : Path} {Y : Word}

def Fits (k r a b : Nat) (Y : Word) (P Q T : Path) :=
  ∀ i, i<k → Y i<3 ∧
    Line 3 (Y i) (alt a b i) (P i) (P (i+1)) ∧
    Line 3 (Y i) (alt b a i) (Q i) (Q (i+1)) ∧
    (i<r → Line 3 (Y i) (alt a b i) (T i) (T (i+1)))

theorem backNext (e : next x y p=some z) : Line 3 x y p z := by
  unfold next at e
  repeat' split at e
  all_goals grind

theorem switch (a b i : Nat) : alt a b (i+1)=alt b a i := by
  unfold alt;split <;> split <;> omega

theorem hit (h : Fits k r a b Y P Q T) :
    run k r a b (P 0) (Q 0) (T 0) (P k) (Q k)=true := by
  induction k generalizing a b r Y P Q T with
  | zero => simp [run]
  | succ k ih =>
    have tail : Fits k (r-1) b a (Shift Y 1) (fun i => P (i+1))
        (fun i => Q (i+1)) (fun i => T (i+1)) := by
      intro i e
      obtain ⟨d,l,m,p⟩ := h (i+1) (by omega)
      rw [switch] at l m p
      unfold Shift
      rw [Nat.add_comm 1 i]
      exact ⟨d,l,m,fun t => p (by omega)⟩
    have e : run k (r-1) b a (P 1) (Q 1) (T 1) (P (k+1)) (Q (k+1))=true := ih tail
    obtain ⟨d,l,m,p⟩ := h 0 (by omega)
    have x : next (Y 0) a (P 0)=some (P 1) := l.next
    have y : next (Y 0) b (Q 0)=some (Q 1) := m.next
    rw [run,List.any_eq_true]
    refine ⟨Y 0,by simp;omega,?_⟩
    rw [x,y]
    cases r with
    | zero =>
      rw [idle k] at e
      exact e
    | succ r =>
      have u : trial (Y 0) a (r+1) (T 0)=some (T 1) := (p (by omega)).next
      rw [u];exact e

def put {α : Type} (x : α) (p : Nat → α) : Nat → α
  | 0 => x
  | i+1 => p i

theorem read (e : run k r a b p q h f g=true) :
    ∃ Y P Q T, Fits k r a b Y P Q T ∧ P 0=p ∧ Q 0=q ∧ T 0=h ∧ P k=f ∧ Q k=g := by
  induction k generalizing p q h a b r with
  | zero =>
    simp [run] at e
    exact ⟨fun _ => 0,fun _ => p,fun _ => q,fun _ => h,
      fun _ l => by omega,rfl,rfl,rfl,e⟩
  | succ k ih =>
    rw [run,List.any_eq_true] at e
    obtain ⟨y,w,rh⟩ := e
    simp at w
    split at rh
    · rename_i A B C x z t
      have e : 0<r → Line 3 y a h C := by
        intro l
        unfold trial at t
        rw [ite_eq_right (by omega)] at t
        exact backNext t
      obtain ⟨Y,P,Q,T,d,l,m,o,u,v⟩ := ih rh
      refine ⟨put y Y,put p P,put q Q,put h T,?_,rfl,rfl,rfl,u,v⟩
      intro i j
      cases i with
      | zero =>
        simp only [put,l,m,o]
        exact ⟨by omega,backNext x,backNext z,e⟩
      | succ i =>
        obtain ⟨y,g,f,h⟩ := d i (by omega)
        simp only [put,switch]
        exact ⟨y,g,f,fun t => h (by omega)⟩
    contradiction

theorem follows (dy : Digits 3 Y)
    (p : ∀ i, i<k → Line 3 (Y i) (alt a b i) (P i) (P (i+1))) :
    follow a b Y (P 0) k=true := by
  induction k generalizing a b Y P with
  | zero => rfl
  | succ k ih =>
    have e : next (Y 0) a (P 0)=some (P 1) := (p 0 (by omega)).next
    rw [follow,e]
    refine ih (Y:=Shift Y 1) (P:=fun i => P (i+1)) (fun i => dy (1+i)) ?_
    intro i l
    have s := p (i+1) (by omega)
    rw [switch] at s
    unfold Shift;rw [Nat.add_comm 1 i]
    exact s

end Ribbon.Farey.Alt
