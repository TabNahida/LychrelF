import StripEdge

/-! At the maximum, all but one of the equalities in a
Fine--Wilf window hold. Use the original words for the short
bound and the odd subsequences for the longer one. -/
namespace Ribbon.Farey
open Overlap Window
set_option maxHeartbeats 6500000

variable {u v m i j n b w : Nat} {c d : Nat → Bool} {X Y : Word}

theorem doubleEdge (hu : 2≤u) (hv : 2≤v) (p : Period X u) (q : Period Y v)
    (h : ∀ i,i+3<u+v → X i=Y i) :
    total X (u*v)+2*Y (u+v-3)+Y (u+v-2)=
      total Y (u*v)+2*X (u+v-3)+X (u+v-2) := by
  let A := fun i => total (Shift X i) v
  let B := fun i => total (Shift Y i) v
  have eq (i) (hi : i+2<u) : A i=B i :=
    sum_eq (fun j hj => h (i+j) (by omega))
  have a : total A u=total X (u*v) := by rw [Nat.mul_comm,total_blocks p];exact grid p v
  have b : total B u=total Y (u*v) := by
    rw [total_blocks q]
    have t (i) : total B i=i*total Y v := by
      induction i with
      | zero => simp [total]
      | succ i ih =>
        rw [total,ih,Nat.succ_mul]
        unfold B;rw [shift_sum q]
    exact t u
  have f : A (u-2)+Y (u+v-3)=B (u-2)+X (u+v-3) := by
    have z := sum_last (X:=Shift X (u-2)) (Y:=Shift Y (u-2)) (n:=v) (by omega)
      (fun j hj => h (u-2+j) (by omega))
    simpa only [A,B,Shift,show u-2+(v-1)=u+v-3 by omega] using z
  have tail (j : Nat) (l : 2≤j) (Z : Word) :
      total Z j=total Z (j-2)+Z (j-2)+Z (j-1) := by
    rw [show j=j-2+1+1 by omega,total,total,show j-2+1+1-2=j-2 by omega,
        show j-2+1+1-1=j-2+1 by omega]
  have g : A (u-1)+Y (u+v-3)+Y (u+v-2)=B (u-1)+X (u+v-3)+X (u+v-2) := by
    have z : total (Shift X (u-1)) (v-2)=total (Shift Y (u-1)) (v-2) :=
      sum_eq (fun j hj => h (u-1+j) (by omega))
    unfold A B
    rw [tail _ hv,tail _ hv (Shift Y (u-1)),z]
    simp only [Shift,show u-1+(v-2)=u+v-3 by omega,show u-1+(v-1)=u+v-2 by omega]
    omega
  have z : total A (u-2)=total B (u-2) := sum_eq (fun j hj => eq j (by omega))
  rw [tail _ hu] at a b
  omega

theorem bothEven (hb : 3≤b) (hu : 3≤u) (hv : 3≤v) (cop : Nat.Coprime u v)
    (ev : 2 ∣ u*v) (px : Period X u) (py : Period Y v) (dx : Digits b X)
    (dy : Digits b Y) (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (a : Consecutive X Y)
    (h : Segment b X Y c d m) (hm : u*v+u+v≤m+3) :
    c 0≠c (u*v) ∧ d 0≠d (u*v) := by
  suffices f : ¬(c 0=c (u*v) ∨ d 0=d (u*v)) from
    ⟨fun e => f (.inl e),fun e => f (.inr e)⟩
  intro f
  have p : Period X (u*v) := fun t => congruent px t v
  have q : Period Y (u*v) := by rw [Nat.mul_comm];exact fun t => congruent py t u
  obtain ⟨r,t,z⟩ : ∃ r, r≤1 ∧ c r=c (r+u*v) := by
    rcases f with g|g
    · exact ⟨0,by decide,by simpa using g⟩
    exact ⟨1,by decide,(offset hb p q dx dy h 0 (by omega)).2.1.mp (by simpa using g)⟩
  have k := productSpan cop ev
  have o := parityTotal hb h a (show r+2*(span u*span v)≤m by omega)
  rw [k,←z] at o
  exact unequalPair (by omega) (by omega) cop px py nx ny a r (Nat.add_right_cancel o)

theorem bothShort (hb : 3≤b) (hu : 3≤u) (hv : u<v) (cop : Nat.Coprime u v)
    (sh : b=3 ∨ 2 ∣ u*v) (px : Primitive X u) (py : Primitive Y v)
    (dx : Digits b X) (dy : Digits b Y) (a : Consecutive X Y)
    (h : Segment b X Y c d m) (hm : u*v+u+v≤m+3) :
    c 0≠c (u*v) ∧ d 0≠d (u*v) := by
  by_cases z : 2 ∣ u*v
  · exact bothEven hb hu (by omega) cop z px.1 py.1 dx dy
      (px.varied (by omega)) (py.varied (by omega)) a h hm
  have : b=3 := sh.resolve_right z
  subst b
  have o : u%2=1 ∧ v%2=1 := by
    have a : ¬2 ∣ u := fun e => z (Nat.dvd_mul_right_of_dvd e v)
    have b : ¬2 ∣ v := fun e => z (Nat.dvd_mul_left_of_dvd e u)
    omega
  obtain ⟨k,ax,ay⟩ := a
  by_cases zero : k=0
  · exact both3bits hu (by omega) o.1 o.2 cop px py
      (fun i => by have := ax i;omega) (fun i => by have := ay i;omega) h hm
  have r := both3bits hu (by omega) o.1 o.2 cop (barPrim dx px) (barPrim dy py)
    (fun i => by unfold bar;have := ax i;omega)
    (fun i => by unfold bar;have := ay i;omega)
    (complement (by decide) dx dy h) hm
  simpa using r

def Missing (u v j : Nat) (X Y : Word) :=
  ∀ i,i+1<u+v → i≠j → X i=Y i

theorem shortPatch (hb : 3≤b) (hu : 3≤u) (hv : u<v) (cop : Nat.Coprime u v)
    (sh : b=3 ∨ 2 ∣ u*v) (px : Primitive X u) (py : Primitive Y v)
    (dx : Digits b X) (dy : Digits b Y) (a : Consecutive X Y)
    (h : Segment b X Y c d m) (hm : u*v+u+v≤m+3) :
    Missing u v (u+v-3) X Y := by
  have g := bothShort hb hu hv cop sh px py dx dy a h hm
  have p : Period X (u*v) := fun t => congruent px.1 t v
  have q : Period Y (u*v) := by rw [Nat.mul_comm];exact fun t => congruent py.1 t u
  have side (j) (l : j+u*v≤m) : c j≠c (j+u*v) ∧ d j≠d (j+u*v) := by
    induction j with
    | zero => simpa using g
    | succ j ih =>
      have e := offset hb p q dx dy h j (by omega)
      have f := ih (by omega)
      exact ⟨fun t => f.2 (e.2.1.mpr t),fun t => f.1 (e.1.mpr t)⟩
  have first (i) (t : i+3<u+v) :=
    (offset hb p q dx dy h i (by omega)).2.2 (side i (by omega)).1
  intro i li ne
  by_cases t : i+3<u+v
  · exact first i t
  have endPt : i=u+v-2 := by omega
  subst i
  have edge := doubleEdge (by omega) (by omega) px.1 py.1 first
  have sum := bitTotal hb h a (show u*v≤m by omega)
  have flip : ∀ a b : Bool, a≠b → a.toNat+b.toNat=1 := by decide
  have := flip _ _ g.1
  have := flip _ _ g.2
  obtain ⟨k,ax,ay⟩ := a
  have := ax (u+v-2)
  have := ay (u+v-2)
  omega

#print axioms shortPatch
end Ribbon.Farey
