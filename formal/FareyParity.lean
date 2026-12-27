import FareyWeights

/-! The two carry bits cannot both change on translating a long
ordinary strip by uv. When uv is even neither one can be unchanged. -/
namespace Ribbon.Farey
open Overlap Window
set_option maxHeartbeats 5000000

variable {b u v m w i r j : Nat} {X Y : Word} {c d : Nat → Bool}

theorem bitTotal (hb : 3≤b) (h : Segment b X Y c d m) (a : Consecutive X Y)
    (e : i≤m) :
    total X i+(c i).toNat+(d i).toNat=total Y i+(c 0).toNat+(d 0).toNat := by
  obtain ⟨k,ax,ay⟩ := a
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨l,t⟩ := ordinary hb (ax i) (ay i) (h i (by omega)).1
    have := ih (by omega)
    rw [total,total,l]
    omega

theorem parityTotal (hb : 3≤b) (h : Segment b X Y c d m) (a : Consecutive X Y)
    (e : r+2*i≤m) :
    total (sample r X) i+(c (r+2*i)).toNat=total (sample r Y) i+(c r).toNat := by
  obtain ⟨k,ax,ay⟩ := a
  induction i with
  | zero => simp [total]
  | succ i ih =>
    have l := (ordinary hb (ax (r+2*i+1)) (ay (r+2*i+1)) (h (r+2*i+1) (by omega)).1).1
    have z := (ordinary hb (ax (r+2*i)) (ay (r+2*i)) (h (r+2*i) (by omega)).1).2
    have := ih (by omega)
    rw [total,total,show r+2*(i+1)=r+2*i+1+1 by omega,l]
    unfold sample at *
    omega

theorem fixed (hb : 3≤b) (hu : 3≤u) (hv : 3≤v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits b X) (dy : Digits b Y)
    (nx : ¬FlatWord X) (a : Consecutive X Y)
    (h : Segment b X Y c d m) (hm : u*v+u+v≤m+2) :
    c 0=c (u*v) ∨ d 0=d (u*v) := by
  have p : Period X (u*v) := fun t => congruent px t v
  have q : Period Y (u*v) := by rw [Nat.mul_comm];exact fun t => congruent py t u
  by_cases z : c 0=c (u*v)
  · exact .inl z
  by_cases l : d 0=d (u*v)
  · exact .inr l
  have both (i : Nat) (hi : i+u*v≤m) :
      c i≠c (i+u*v) ∧ d i≠d (i+u*v) := by
    induction i with
    | zero => simpa using And.intro z l
    | succ i ih =>
      have g := offset hb p q dx dy h i (by omega)
      have t := ih (by omega)
      exact ⟨fun e => t.2 (g.2.1.mpr e),fun e => t.1 (g.1.mpr e)⟩
  have e (i) (t : i+2<u+v) :=
    (offset hb p q dx dy h i (by omega)).2.2 (both i (by omega)).1
  have s := oneSide (by omega) (by omega) cop px py a nx e
  have v := bitTotal hb h a (show u*v≤m by omega)
  have flip : ∀ a b : Bool, a≠b → a.toNat+b.toNat=1 := by decide
  have := flip _ _ z
  have := flip _ _ l
  omega

theorem productSpan (cop : Nat.Coprime u v) (ev : 2 ∣ u*v) :
    2*(span u*span v)=u*v := by
  unfold span
  by_cases a : 2 ∣ u
  · have f : ¬2 ∣ v := fun d => by
      have := (cop.coprime_dvd_left a).eq_one_of_dvd d;omega
    rw [ite_eq_left a,ite_eq_right f,←Nat.mul_assoc,show 2*(u/2)=u by omega]
  have f : 2 ∣ v := by
    by_cases d : 2 ∣ v
    · exact d
    have := parity a d;omega
  rw [ite_eq_right a,ite_eq_left f,Nat.mul_left_comm,show 2*(v/2)=v by omega]

theorem unequalPair (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (nx : ¬FlatWord X) (ny : ¬FlatWord Y)
    (a : Consecutive X Y) (r : Nat) :
    total (sample r X) (span u*span v) ≠ total (sample r Y) (span u*span v) := by
  have l := spaced r px
  have z := spaced r py
  have co := (cop.coprime_dvd_left (divides u)).coprime_dvd_right (divides v)
  rw [total_blocks z,Nat.mul_comm,total_blocks l]
  obtain ⟨k,ax,ay⟩ := a
  by_cases e : 2 ∣ u
  · have d : ¬2 ∣ v := fun f => by
      have := (cop.coprime_dvd_left e).eq_one_of_dvd f;omega
    exact Ne.symm (unequal (pos hv) co.symm z (k:=k) (fun i => ay (r+2*i))
      (fun h => ny (oddFlat d py h)))
  exact unequal (pos hu) co l (k:=k) (fun i => ax (r+2*i)) (fun h => nx (oddFlat e px h))

theorem evenBound (hb : 3≤b) (hu : 3≤u) (hv : 3≤v) (cop : Nat.Coprime u v)
    (ev : 2 ∣ u*v) (px : Period X u) (py : Period Y v) (dx : Digits b X)
    (dy : Digits b Y) (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (a : Consecutive X Y)
    (h : Segment b X Y c d m) : m+3≤endAt u v := by
  unfold endAt
  apply Classical.byContradiction
  intro e
  have f := fixed hb hu hv cop px py dx dy nx a h (by omega)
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

theorem evenExact (hb : 4≤b) (hu : 3≤u) (hv : 3≤v) (cop : Nat.Coprime u v)
    (ev : 2 ∣ u*v) : Can b u v m ↔ m+3≤endAt u v := by
  refine ⟨?_,baseline (by omega) hu hv cop⟩
  rintro ⟨_,_,_,_,dx,dy,x,y,h⟩
  by_cases l : u*v+2≤m
  · have nx := x.varied (by omega)
    have ny := y.varied (by omega)
    have c := narrow hb (by omega) (by omega) cop x.1 y.1 dx dy nx ny h l
    exact evenBound (by omega) hu hv cop ev x.1 y.1 dx dy nx ny c h
  unfold endAt;omega

#print axioms evenExact
end Ribbon.Farey
