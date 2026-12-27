import AltTotal

/-! The path language reads actual periodic strips. The four
repeated letters are taken from the first period of the high word. -/
namespace Ribbon.Farey.AltCount
open Overlap
set_option maxHeartbeats 6500000
variable {b x z p q v n r i : Nat} {Y A : Word} {w : List Nat}

def Spells (w : List Nat) (Y : Word) :=
  ∀ i,i<w.length → w[i]?=some (Y i)

def Steps (b x z : Nat) (Y : Word) (p q n : Nat) :=
  ∃ S : Word, S 0=p ∧ S n=q ∧ p<4 ∧
    ∀ i,i<n → Edge b (alt x z i) (Y i) (S i) (S (i+1))

theorem readRun (g : Spells w Y) :
    Run b x z p q w ↔ Steps b x z Y p q w.length := by
  induction w generalizing x z p Y with
  | nil =>
    simp only [Run,List.length_nil]
    constructor
    · rintro ⟨rfl,a⟩
      exact ⟨fun _ => p,rfl,rfl,a,by intro i t;omega⟩
    rintro ⟨s,a,d,k,_⟩
    exact ⟨a.symm.trans d,k⟩
  | cons y w ih =>
    have z0 : y=Y 0 := by simpa using g 0 (by simp)
    have t : Spells w (Shift Y 1) := by
      intro i l
      simpa only [Shift,List.getElem?_cons_succ,show 1+i=i+1 by omega] using g (i+1) (by simp [l])
    have t' (i) : Shift Y 1 i=Y (i+1) := by unfold Shift;rw [Nat.add_comm]
    rw [Run,List.length_cons]
    constructor
    · rintro ⟨s,h,c⟩
      obtain ⟨S,u,r,_,e⟩ := (ih t).mp c
      let P : Word := fun i => if i=0 then p else S (i-1)
      have v (i) : P (i+1)=S i := by simp [P]
      refine ⟨P,rfl,by rw [v,r],h.1,?_⟩
      rintro (_|i) h'
      · rw [v,u,←z0];exact h
      rw [v,v,Alt.switch,←t']
      exact e i (by omega)
    rintro ⟨S,u,r,h,e⟩
    have d := e 0 (by omega)
    rw [u,←z0] at d
    refine ⟨S 1,d,(ih t).mpr ⟨fun i => S (i+1),rfl,r,d.2.1,?_⟩⟩
    intro i hi
    rw [t',←Alt.switch]
    exact e (i+1) (by omega)

theorem repeated (p : Period Y v) (g : Spells w Y) (len : w.length=v)
    (small : r≤v) : Spells (w++w.take r) Y := by
  intro i hi
  by_cases t : i<v
  · rw [List.getElem?_append_left (by omega),g _ (by omega)]
  have e : i-v<r := by simp only [List.length_append,List.length_take] at hi;omega
  rw [List.getElem?_append_right (by omega),len,List.getElem?_take]
  simp only [e,ite_true,g (i-v) (by omega)]
  have := p (i-v)
  rw [Nat.sub_add_cancel (by omega)] at this
  rw [this]

theorem twice (odd : v%2=1) (len : w.length=v) :
    Run b x z p q (w++w.take r) ↔ ∃ j,Run b x z p j w ∧ Run b z x j q (w.take r) := by
  rw [join,len,show alt x z v=z by simp [alt,odd],show alt z x v=x by simp [alt,odd]]

def Path (b x z : Nat) (Y : Word) (n : Nat) :=
  ∃ c d,Segment b (alt x z) Y c d n

theorem decode (p : Period Y v) (g : Spells w Y) (len : w.length=v) (small : r≤v)
    (hv : 0<v) :
    (∃ a f,Run b x z a f (w++w.take r)) ↔ Digits b Y ∧ Path b x z Y (v+r) := by
  have l : (w++w.take r).length=v+r := by
    rw [List.length_append,List.length_take,len,Nat.min_eq_left small]
  have t (a f) : Run b x z a f (w++w.take r) ↔ Steps b x z Y a f (v+r) := by
    rw [readRun (repeated p g len small),l]
  constructor
  · rintro ⟨a,f,h⟩
    obtain ⟨S,u,d,ha,e⟩ := (t _ _).mp h
    have bound (i) (l : i≤v+r) : S i<4 := by
      cases i with
      | zero => rwa [u]
      | succ i => exact (e i (by omega)).2.1
    constructor
    · intro i
      rw [←periodic_mod p i]
      exact (e (i%v) (by have := Nat.mod_lt i hv;omega)).2.2.1
    refine ⟨fun i => lowBit (S i),fun i => highBit (S i),?_⟩
    intro i hi
    simp only [Column,lo (bound i (by omega)),lo (bound (i+1) hi),Farey.hi]
    exact (e i hi).2.2.2
  rintro ⟨dy,c,d,h⟩
  let S := fun i => 2*(c i).toNat+(d i).toNat
  have val (i) : S i<4 ∧ S i/2=(c i).toNat ∧ S i%2=(d i).toNat := by
    unfold S;cases c i <;> cases d i <;> decide
  refine ⟨S 0,S (v+r),(t _ _).mpr ⟨S,rfl,rfl,(val _).1,?_⟩⟩
  intro i hi
  refine ⟨(val _).1,(val _).1,dy i,?_⟩
  rw [col,(val i).2.1,(val i).2.2,(val (i+1)).2.1,(val (i+1)).2.2]
  exact h i hi

#print axioms decode
end Ribbon.Farey.AltCount
