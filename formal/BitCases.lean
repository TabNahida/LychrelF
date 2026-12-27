import BitPrimitive

/-! For a fixed low orientation the high list and both initial
carry bits are characterized together. -/
namespace Ribbon.Binary.Four
open Overlap Farey
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {v n i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

variable {a : State} {xs : List Nat}

theorem shape (hv : 3≤v) (kind : v%6=5 ∨ v%6=1) (h : Shown v a xs) :
    (v%6=5 ∧ a=3 ∧ words v (3,3,1,2) (1,3,2,2) xs) ∨
    (v%6=1 ∧ a=2 ∧ words v (2,2,1,3) (1,2,3,3) xs) := by
  obtain ⟨Y,c,d,dy,q,seg,ea,ex⟩ := h
  let S := fun i => packed (c i) (d i)
  have odd : v%2=1 := by omega
  have h : Segment 2 first Y c d (2*v+2*v) := by rwa [show 2*v+2*v=4*v by omega]
  have t : Twice first Y S (2*v) := ⟨dig,dy,mulPeriod prim.1 _,
    by rw [Nat.mul_comm];exact mulPeriod q.1 _,readSegment dig dy h⟩
  have d0 : diff S (2*v) 0≠0 := by
    intro eq
    have e := close (by decide) (by omega : 2≤v) (prime2 odd) dig dy prim q h eq
    have k := oddSide (by decide) (by omega) odd (prime2 odd) e;omega
  have step := t.shift v (by omega)
  rw [sig,ite_eq_right (by omega)] at step
  simp only [diff,Nat.zero_add,show v+2*v=3*v by omega] at d0 step
  have g : Good (S 0,S v,S (2*v),S (3*v)) := ⟨d0,step⟩
  have f := translate odd dy q.1 (show Reads first Y S (4*v) from readSegment dig dy seg)
  rw [ex] at f
  have len : xs.length=v := by rw [←ex,size]
  have b := boundaries g f (by rw [len];exact kind)
  change S 0=a at ea
  rcases b with ⟨e,u,w⟩|⟨e,u,w⟩
  · rw [u,w] at f
    exact .inl ⟨by omega,ea.symm.trans (congrArg Prod.fst u),len,f⟩
  rw [u,w] at f
  exact .inr ⟨by omega,ea.symm.trans (congrArg Prod.fst u),len,f⟩

theorem fiveRule : Shown (6*n+5) a xs ↔ a=3 ∧ five n xs := by
  constructor
  · intro h
    rcases shape (by omega) (by omega) h with ⟨_,x,k⟩|⟨g,_⟩
    · rw [spellingA] at k;exact ⟨x,k⟩
    omega
  rintro ⟨rfl,f⟩
  have t := f
  rw [←spellingA] at t
  apply showPath (by omega) (by omega) t
  obtain ⟨_,⟨w,_,rfl⟩,rfl⟩ := f;exact ⟨0,1,w,by decide,rfl⟩

theorem oneRule : Shown (6*n+7) a xs ↔ a=2 ∧ one n xs := by
  constructor
  · intro h
    rcases shape (by omega) (by omega) h with ⟨g,_⟩|⟨_,x,k⟩
    · omega
    rw [spellingB] at k;exact ⟨x,k⟩
  rintro ⟨rfl,f⟩
  have t := f
  rw [←spellingB] at t
  apply showPath (by omega) (by omega) t
  obtain ⟨_,⟨w,_,rfl⟩,rfl⟩ := f;exact ⟨1,0,w,by decide,rfl⟩

#print axioms fiveRule
#print axioms oneRule
end Ribbon.Binary.Four
