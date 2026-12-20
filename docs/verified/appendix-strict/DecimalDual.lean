import DecimalGraph
import DecimalRun

/-! Complementing digits, including the delayed high digit. -/
namespace FourPhase

def dual (i : Cut) : Cut :=
  ⟨1-i.c₀,1-i.h₀,1-i.c₁,1-i.h₁,1-i.c₂,1-i.h₂,1-i.c₃,10-i.w⟩

def Legal (i : Cut) : Prop :=
  i.c₀ ≤ 1 ∧ i.h₀ ≤ 1 ∧ i.c₁ ≤ 1 ∧ i.h₁ ≤ 1 ∧
  i.c₂ ≤ 1 ∧ i.h₂ ≤ 1 ∧ i.c₃ ≤ 1 ∧ i.w ≤ 10

theorem same_dual {c h C H q t : Nat} (a : Same c h C H q t) (c₁ : C ≤ 1) (h₁ : H ≤ 1) :
    Same (1-c) (1-h) (1-C) (1-H) (18-q) (18-t) := by
  obtain ⟨_,_,_,x,y,_,_,_,_,_⟩ := a
  exact ⟨by omega,by omega,by omega,9-x,9-y,by omega,by omega,by omega,by omega,by omega⟩

theorem last_dual {c w C W q t : Nat} (a : Last c w C W q t) (c₁ : C ≤ 1) (b : W ≤ 10) :
    Last (1-c) (10-w) (1-C) (10-W) (18-q) (18-t) := by
  obtain ⟨_,_,h,x,y,_,_,_,_,_,_,_⟩ := a
  exact ⟨by omega,by omega,1-h,9-x,9-y,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega⟩

theorem legal {i o : Cut} {q t : Nat} (a : Block o i q t) : Legal o := by
  obtain ⟨_,_,_,u,v,w,d⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩ := d
  exact ⟨u.1,u.2.1,v.1,v.2.1,w.1,w.2.1,by omega,by omega⟩

theorem block_dual {i o : Cut} {q t : Nat} (a : Block o i q t) (b : Legal i) :
    Block (dual o) (dual i) (18-q) (18-t) := by
  obtain ⟨_,_,_,u,v,w,d⟩ := a
  obtain ⟨e,f,g,h,j,k,l,m⟩ := b
  exact ⟨_,_,_,same_dual u e f,same_dual v g h,same_dual w j k,last_dual d l m⟩

def reflect (i : Stream) : Stream := fun t => dual (i t)

theorem path_dual {i o : Stream} {k : Nat} (p : Path k o i) (b : ∀ t, Legal (i t)) :
    Path k (reflect o) (reflect i) := by
  induction k generalizing i with
  | zero => rw [Path] at *; rw [p]
  | succ k ih =>
    obtain ⟨m,h,q,v⟩ := p
    exact ⟨_,ih h (fun t => legal (v t)),fun t => 18-q t,fun t => block_dual (v t) (b t)⟩

#print axioms FourPhase.block_dual
#print axioms FourPhase.path_dual
end FourPhase
