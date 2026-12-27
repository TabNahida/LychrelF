import AltCodes

/-! Connect the explicit list to the same two full copies and
partial third copy as in the ternary length proof. -/
namespace Ribbon.Farey.Alt
open Overlap AltCount
set_option maxHeartbeats 6500000
variable {a b k v r : Nat} {p q h f g : State} {P Q T : Path}
    {Y : Word} {w : List Nat}

def digitsAt : Nat → Word → List Nat
  | 0,_ => []
  | k+1,Y => Y 0 :: digitsAt k (Shift Y 1)

theorem digitsLen (k : Nat) (Y : Word) : (digitsAt k Y).length=k := by
  induction k generalizing Y <;> simp_all [digitsAt]

theorem atIndex (k : Nat) (Y : Word) (i : Nat) (u : i<k) :
    (digitsAt k Y)[i]?=some (Y i) := by
  induction k generalizing i Y with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [digitsAt,List.getElem?_cons_succ,ih (Shift Y 1) i (by omega)]
      simp [Shift,Nat.add_comm]

theorem spellsAt (g : Spells w Y) (l : w.length=k) : w=digitsAt k Y := by
  apply List.ext_getElem?
  intro i
  by_cases t : i<k
  · rw [g i (by omega),atIndex _ _ _ t]
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by rw [digitsLen];omega)]

theorem encode (h : Fits k r a b Y P Q T) :
    digitsAt k Y ∈ walks k r a b (P 0) (Q 0) (T 0) (P k) (Q k) := by
  induction k generalizing a b r Y P Q T with
  | zero => simp [digitsAt,walks]
  | succ k ih =>
    have tail : Fits k (r-1) b a (Shift Y 1) (fun i => P (i+1))
        (fun i => Q (i+1)) (fun i => T (i+1)) := by
      intro i e
      obtain ⟨d,l,m,p⟩ := h (i+1) (by omega)
      rw [switch] at l m p
      unfold Shift
      rw [Nat.add_comm 1 i]
      exact ⟨d,l,m,fun t => p (by omega)⟩
    have e : digitsAt k (Shift Y 1) ∈ walks k (r-1) b a
      (P 1) (Q 1) (T 1) (P (k+1)) (Q (k+1)) := ih tail
    obtain ⟨d,l,m,p⟩ := h 0 (by omega)
    have x : next (Y 0) a (P 0)=some (P 1) := l.next
    have y : next (Y 0) b (Q 0)=some (Q 1) := m.next
    rw [walks,List.mem_flatMap]
    refine ⟨Y 0,by simp;omega,?_⟩
    rw [x,y]
    cases r with
    | zero =>
      rw [zeroH k] at e
      exact List.mem_map.mpr ⟨_,e,rfl⟩
    | succ r =>
      have u : trial (Y 0) a (r+1) (T 0)=some (T 1) := (p (by omega)).next
      rw [u];exact List.mem_map.mpr ⟨_,e,rfl⟩

theorem recover (e : w ∈ walks k r a b p q h f g) :
    ∃ Y P Q T, Fits k r a b Y P Q T ∧ P 0=p ∧ Q 0=q ∧ T 0=h ∧ P k=f ∧ Q k=g ∧
      w=digitsAt k Y := by
  induction k generalizing p q h a b r w with
  | zero =>
    rw [walks] at e
    split at e
    · rename_i d
      exact ⟨fun _ => 0,fun _ => p,fun _ => q,fun _ => h,
        fun _ l => by omega,rfl,rfl,rfl,d.1,d.2,List.mem_singleton.mp e⟩
    contradiction
  | succ k ih =>
    rw [walks,List.mem_flatMap] at e
    obtain ⟨y,c,rh⟩ := e
    simp at c
    split at rh
    · rename_i A B C x z t
      have e : 0<r → Line 3 y a h C := by
        intro l
        unfold trial at t
        rw [ite_eq_right (by omega)] at t
        exact backNext t
      obtain ⟨w,mem,rfl⟩ := List.mem_map.mp rh
      obtain ⟨Y,P,Q,T,d,l,m,o,u,v,rfl⟩ := ih mem
      refine ⟨put y Y,put p P,put q Q,put h T,?_,rfl,rfl,rfl,u,v,?_⟩
      · intro i j
        cases i with
        | zero =>
          simp only [put,l,m,o]
          exact ⟨by omega,backNext x,backNext z,e⟩
        | succ i =>
          obtain ⟨y,g,f,h⟩ := d i (by omega)
          simp only [put,switch]
          exact ⟨y,g,f,fun t => h (by omega)⟩
      have eq : Shift (put y Y) 1=Y := by funext i;unfold Shift;rw [Nat.add_comm];rfl
      rw [digitsAt,eq];rfl
    contradiction

#print axioms recover
end Ribbon.Farey.Alt
