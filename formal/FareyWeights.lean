import FareyAlphabet

/-! A nearly complete common prefix bounds the difference of the
weights over a full product period. -/
namespace Ribbon.Farey
open Overlap
set_option maxHeartbeats 4500000

variable {b u v k n i t j m : Nat} {X Y : Word} {c d : Nat → Bool}

theorem sum_eq (e : ∀ i, i<n → X i=Y i) : total X n=total Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i h => e i (by omega)),e n (by omega)]

theorem sum_last (hn : 0<n) (e : ∀ i, i+1<n → X i=Y i) :
    total X n+Y (n-1)=total Y n+X (n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    have t : total X n=total Y n := sum_eq (fun i h => e i (by omega))
    rw [total,total,t,Nat.succ_sub_one];omega

theorem sum_both (X Y : Word) (n : Nat) :
    total (fun i => X i + Y i) n=total X n+total Y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,total,ih];omega

theorem shift_sum (p : Period X u) (i : Nat) : total (Shift X i) u=total X u := by
  have l (j : Nat) : total (Shift X i) j+total X i=total X (i+j) := by
    induction j with
    | zero => simp [total]
    | succ j ih =>
      change total (Shift X i) j + X (i+j)+total X i=total X (i+j)+X (i+j)
      omega
  have r (k : Nat) : total X (k+u)=total X k+total X u := by
    induction k with
    | zero => simp [total]
    | succ k ih => rw [Nat.succ_add,total,total,ih,p];omega
  have := l u
  rw [r] at this;omega

theorem grid (p : Period X u) (v : Nat) :
    total (fun i => total (Shift X i) v) u=v*total X u := by
  induction v with
  | zero =>
    have z (n) : total (fun _ => 0) n=0 := by
      induction n <;> simp_all only [total,Nat.add_zero]
    simpa only [total,Nat.zero_mul] using z u
  | succ v ih =>
    have s (i : Nat) : total (Shift X i) (v+1)=total (Shift X i) v+Shift X v i := by
      rw [total];unfold Shift;rw [Nat.add_comm i v]
    simp only [s];rw [sum_both _ (Shift X v),ih,shift_sum p,Nat.succ_mul]

theorem edge (hu : 0<u) (hv : 0<v) (p : Period X u) (q : Period Y v)
    (h : ∀ i,i+2<u+v → X i=Y i) :
    v*total X u+Y (u-1+(v-1))=u*total Y v+X (u-1+(v-1)) := by
  let A := fun i => total (Shift X i) v
  let B := fun i => total (Shift Y i) v
  have eq (i) (hi : i+1<u) : A i=B i :=
    sum_eq (fun j hj => h (i+j) (by omega))
  have a : total A u=v*total X u := grid p v
  have b (j) : total B j=j*total Y v := by
    induction j with
    | zero => simp [total]
    | succ u ih =>
      rw [total, ih,Nat.succ_mul]
      unfold B;rw [shift_sum q]
  have z := sum_last hu eq
  rw [a,b] at z
  have t : A (u-1)+Y (u-1+(v-1))=B (u-1)+X (u-1+(v-1)) :=
    sum_last (X:=Shift X (u-1)) (Y:=Shift Y (u-1)) hv (fun j hj => h (u-1+j) (by omega))
  omega

theorem unequal (hu : 0<u) (cop : Nat.Coprime u v) (p : Period X u)
    (ax : ∀ i, X i=k ∨ X i=k+1) (nx : ¬FlatWord X) :
    v*total X u≠u*t := by
  intro eq
  have div : u ∣ v*total X u := ⟨t,eq⟩
  obtain ⟨j,e⟩ := cop.dvd_of_dvd_mul_left div
  have a := total_above (X:=X) (a:=k) (fun i => by have := ax i;omega) u
  have b := total_below (X:=X) (a:=k+1) (fun i => by have := ax i;omega) u
  obtain ⟨i,z⟩ := differs nx
  have ex : (∃ i, X i=k) ∧ ∃ i, X i=k+1 := by
    rcases ax i with w|w
    · exact ⟨⟨i,w⟩,i+1,by have := ax (i+1);omega⟩
    exact ⟨⟨i+1,by have := ax (i+1);omega⟩,i,w⟩
  obtain ⟨⟨x,l⟩,y,r⟩ := ex
  have d := a.2 (y%u) (Nat.mod_lt y hu) (by rw [periodic_mod p,r];omega)
  have f := b.2 (x%u) (Nat.mod_lt x hu) (by rw [periodic_mod p,l];omega)
  rw [e] at d f
  have := Nat.lt_of_mul_lt_mul_left d
  have := Nat.lt_of_mul_lt_mul_left f
  omega

theorem oneSide (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (p : Period X u) (q : Period Y v) (a : Consecutive X Y)
    (nx : ¬FlatWord X) (h : ∀ i,i+2<u+v → X i=Y i) :
    total X (u*v)+1=total Y (u*v) ∨ total Y (u*v)+1=total X (u*v) := by
  obtain ⟨k,ax,ay⟩ := a
  have := edge hu hv p q h
  have := unequal (t:=total Y v) hu cop p ax nx
  have := ax (u-1+(v-1))
  have := ay (u-1+(v-1))
  rw [total_blocks q,Nat.mul_comm u v,total_blocks p]
  omega

end Ribbon.Farey
