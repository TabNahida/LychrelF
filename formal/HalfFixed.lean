import HalfRim

/-! A cycle of two successive samples, modulo one pad, is a fixed point. -/
namespace Half
open Coded
set_option maxHeartbeats 3400000
variable {h n k : Nat} {B : Board} {r v : Nat → Rim} {u : Nat → Nat}

theorem descend (g : Good B) (p : 0<h) (pu : Period h u) (pr : Period h r)
    (l : ∀ i, (r i).x.length=n) (d : ∀ i, (r i).x=(v i).word) (e : Ring B k u r) :
    ∃ j w, Period h w ∧ Ring B j w v ∧ (Fixed w v → Fixed u r) := by
  let next i := (B k).hop (u i) (r i).s
  have per : Period h next := by intro i;unfold next;rw [pu,pr]
  have chain (i : Nat) : (next i).rank<(next (i+1)).rank ∨
      ((next i).rank=(next (i+1)).rank ∧ (next i).child=(next (i+1)).child ∧
       (B k).backName (next i).rank (next i).node=(u i,(r i).s) ∧
       ∃ a b, Arc.mk (next i).node (next (i+1)).node (v i).s a b ∈
        (B (next i).child).rows ∧ Window a b (v i).x (v (i+1)).word) := by
    obtain ⟨a,b,t,c⟩ := e i
    rw [d] at c
    obtain ⟨f,y,z,m⟩ := exposed c
    rw [d] at z
    rcases (g.safe k _ t).2 _ (v i).tri _ m with w|⟨w,b,l,x⟩
    · exact Or.inl w
    · exact Or.inr ⟨w,b,l,f,y,x,z⟩
  have mono (i : Nat) : (next i).rank≤(next (i+1)).rank := by
    rcases chain i with m|m
    · exact Nat.le_of_lt m
    · exact Nat.le_of_eq m.1
  have eq := flat (u:=fun i => (next i).rank) p (by intro i;dsimp;rw [per]) mono
  have on (i : Nat) := (chain i).resolve_left (Nat.not_lt.mpr (Nat.le_of_eq (eq i).symm))
  have fixed := constant (f:=fun i => (next i).child) fun i => (on i).2.1
  refine ⟨(next 0).child,fun i => (next i).node,?_,?_,?_⟩
  · intro i;dsimp;rw [per]
  · intro i
    rw [← fixed i]
    exact (on i).2.2.2
  · intro s i
    have t := (on i).2.2.1
    have j : (next i).node=(next (i+1)).node := (s i).1
    have rank : (next i).rank=(next (i+1)).rank := eq i
    rw [j,rank,(on (i+1)).2.2.1] at t
    obtain ⟨m,f⟩ := Prod.mk.inj t.symm
    refine ⟨m,Rim.eqSum ?_ f ?_⟩
    · rw [l,l]
    · rw [d,d];exact (s i).2

theorem Ring.fixed (g : Good B) (p : 0<h) (pu : Period h u) (pr : Period h r)
    (l : ∀ i, (r i).x.length=n) (e : Ring B k u r) : Fixed u r := by
  induction n using Nat.strongRecOn generalizing k u r with
  | ind n ih =>
    by_cases z : n<2
    · exact e.short g p pu pr l z
    let v i := rim (r i).x
    have pv : Period h v := by intro i;unfold v;rw [pr]
    have d (i : Nat) : (r i).x=(v i).word := rimEq (by rw [l];omega)
    have len (i : Nat) : (v i).x.length=n-2 := by
      have t := l i
      rw [d,Rim.word,frameLen] at t
      omega
    obtain ⟨j,w,f,b,s⟩ := descend g p pu pr l d e
    exact s (ih (n-2) (by omega) f pv len b)

variable {X : Nat → Bits}
theorem closed (g : Good B) (p : 0<h) (per : Period h X) (size : ∀ i, (X i).length=n)
    (run : ∀ i, Window root root (X i) (pad (X (i+1)))) :
    ∀ i, X i=X (i+1) := by
  have big (i : Nat) : 2≤(X i).length := by
    obtain ⟨z,f,m⟩ := run i
    have a : Step (X i) z := f
    have b : Step z (pad (X (i+1))) := m
    exact Nat.le_trans (by decide : 2≤3) (a.wide b)
  let r i := rim (X i)
  have d (i : Nat) : X i=(r i).word := rimEq (big i)
  have pr : Period h r := by intro i;unfold r;rw [per]
  have l (i : Nat) : (r i).x.length=n-2 := by
    have y := size i;rw [d,Rim.word,frameLen] at y;omega
  have e : Ring B 0 (fun _ => 0) r := by
    intro i
    have y := run i
    rw [d] at y
    obtain ⟨a,b,u,v⟩ := exposed (x:=r i) (y:=⟨1,X (i+1),0⟩) y
    refine ⟨a,b,g.start _ (r i).tri _ v rfl,?_⟩
    rw [←d]
    exact u
  have t := e.fixed g p (fun _ => rfl) pr l
  have slide (i : Nat) : X (i+1)=X (i+1+1) := by
    have eq : mirrorSum (X i)=mirrorSum (X (i+1)) := by rw [d,d];exact (t i).2
    obtain ⟨z,f,m⟩ := run i
    obtain ⟨w,y,a⟩ := run (i+1)
    have k : z=w := Step.sum f y ((size i).trans (size _).symm) eq
    subst w
    exact padsInj (i:=1) (Step.unique m a)
  intro i
  have a := slide (i+h-1)
  rw [show i+h-1+1=i+h by omega,show i+h+1=i+1+h by omega,per,per] at a
  exact a

#print axioms closed
end Half
