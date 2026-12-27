import BitPairs

/-! Two complete joint periods already force the even side
to alternate, unless the carry closes. A three-letter argument
handles a possible final repeat across the seam. -/
namespace Ribbon.Binary
open Overlap Farey
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
variable {u v w m i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

theorem different (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (t : Twice X Y S (u*v))
    (d : diff S (u*v) 0≠0) (l : i+1<u) (e : X i=X (i+1)) (f : Y j=Y (j+1)) : X i≠Y j := by
  obtain ⟨k,_,h,g,_,l1⟩ := coord hu hv cop px py i j (by omega)
  have a (m) : X (k+m)=X (i+m) := congrFun h m
  have b (m) : Y (k+m)=Y (j+m) := congrFun g m
  have x : X k=X i := a 0
  have y : Y k=Y j := b 0
  rw [←x,←y]
  exact localTwo t d (by omega : k+1<u*v) (by rw [x,e,a]) (by rw [y,f,b])

theorem compareThree (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (t : Twice X Y S (u*v))
    (d : diff S (u*v) 0≠0) (l : i<u) (e : X i=X (i+1)) (f : X i≠Y (j+1))
    (early : i+2<u) :
    (X (i+2)=X i → Y j=X i) ∧ (Y j=X i → Y (j+2)≠X i → X (i+2)=X i) := by
  obtain ⟨k,_,h,g,_,w⟩ := coord hu hv cop px py i j l
  have a (m) : X (k+m)=X (i+m) := congrFun h m
  have b (m) : Y (k+m)=Y (j+m) := congrFun g m
  have x : X k=X i := a 0
  have y : Y k=Y j := b 0
  have z := localThree t d (by omega : k+2<u*v) (by rw [x,e,a]) (by rwa [x,b])
  rwa [x,y,a,b] at z

theorem interior (hu : 0<u) (hv : 2≤v) (odd : v%2=1) (cop : Nat.Coprime u v)
    (px : Period X u) (q : Primitive Y v) (t : Twice X Y S (u*v))
    (d : diff S (u*v) 0≠0) (l : i<u) (early : i+2<u) :
    X i≠X (i+1) := by
  intro e
  have bad : ¬Period Y 2 := by intro g;have := Nat.le_of_dvd (by decide : 0<2) (q.2 _ g);omega
  obtain ⟨j,c⟩ := repeatBit (by omega) q.1 t.dy (q.varied hv) bad
  have f : Y (j+1)=Y (j+1+1) := by change Y (j+1)=Y (j+2);omega
  have h := different hu (by omega) cop px q.1 t d (by omega : i+1<u) e f
  have g := compareThree hu (by omega) cop px q.1 t d l e h early
  have z : Y j=X i := by have := t.dx i;omega
  have ne : X i≠Y (j+1+1) := by rwa [←f]
  have v := compareThree hu (by omega) cop px q.1 t d l e ne early
  have n : Y (j+2)≠X i := by omega
  exact h (v.1 (g.2 z n)).symm

theorem noRun (hu : 0<u) (hv : 3≤v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (t : Twice X Y S (u*v))
    (d : diff S (u*v) 0≠0) (l : i+2=u) (e : X i=X (i+1)) (f : X i=X (i+2)) : False := by
  have dual (j) (ne : (j+2)%v≠0) : Y j=X i ∧ Y (j+1)≠X i := by
    obtain ⟨k,_,h,g,s,r⟩ := coord hu (by omega) cop px py i j (by omega)
    have valid : k+2<u*v := by
      by_cases a : k+2=u*v
      · apply (ne ?_).elim
        rw [←Nat.mod_add_mod,s.symm,Nat.mod_add_mod,a,Nat.mul_mod_left]
      omega
    have a (m) : X (k+m)=X (i+m) := congrFun h m
    have b (m) : Y (k+m)=Y (j+m) := congrFun g m
    have x : X k=X i := a 0
    have y : Y k=Y j := b 0
    obtain ⟨p,q⟩ := t.bothThree valid
    rw [x,y,a 1,a 2,←e,←f,b 1,b 2] at p q
    exact tripleFlip ⟨_,t.dx i⟩ ⟨_,t.dy j⟩ ⟨_,t.dy (j+1)⟩ ⟨_,t.dy (j+2)⟩ _ _
      (t.separate d k (by omega)) p q
  have a := (dual 0 (by rw [Nat.mod_eq_of_lt (by omega)];omega)).1
  have b := (dual (v-1) (by
    rw [show v-1+2=1+v by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)];omega)).2
  rw [show v-1+1=0+v by omega,py] at b
  exact b a

theorem alternatingLow (hu : 2≤u) (hv : 2≤v) (even : u%2=0) (odd : v%2=1) (cop : Nat.Coprime u v)
    (p : Primitive X u) (q : Primitive Y v) (t : Twice X Y S (u*v))
    (d : diff S (u*v) 0≠0) : u=2 := by
  have seq (j) (r : j+1<u) : X j=(if j%2=0 then X 0 else 1-X 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have e := interior (by omega) hv odd cop p.1 q t d (i:=j) (by omega) (by omega)
      have y := ih (by omega)
      have := t.dx 0;have := t.dx j;have := t.dx (j+1)
      split at y <;> split <;> omega
  have full (i) (l : i<u) : X i=(if i%2=0 then X 0 else 1-X 0) := by
    by_cases e : i+1<u
    · exact seq i e
    have g := seq (u-2) (by omega)
    rw [ite_eq_left (by omega)] at g
    have f : X (u-2)≠X i := by
      intro a
      apply noRun (by omega) (by omega : 3≤v) cop p.1 q.1 t d (i:=u-2) (by omega)
      · rw [show u-2+1=i by omega,a]
      rw [g,show u-2+2=0+u by omega,p.1 0]
    have := t.dx 0;have := t.dx i;split <;> omega
  have form (i) : X i=if i%2=0 then X 0 else 1-X 0 := by
    rw [←periodic_mod p.1 i,full (i%u) (Nat.mod_lt _ (by omega)),
      Nat.mod_mod_of_dvd i (by omega : 2 ∣ u)]
  have f : Period X 2 := by intro i;rw [form (i+2),form i,Nat.add_mod_right]
  have := Nat.le_of_dvd (by decide : 0<2) (p.2 _ f);omega

#print axioms alternatingLow
end Ribbon.Binary
