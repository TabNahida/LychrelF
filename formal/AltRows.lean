import AltThree

/-! At v=3, group ascending records by their first low digit.
There are five records per row except for the last row. -/
namespace Ribbon.Farey.AltCount
set_option maxHeartbeats 9000000
set_option maxRecDepth 4096
variable {b x z i j k p : Nat} {w : List Nat}

def Trio (b x z i j k : Nat) :=
  (x=0 ∧ z=2 ∧ i=1 ∧ j=1 ∧ k+1=b) ∨
  (z=x+1 ∧ (
    (i=x ∧ j=z ∧ k=x) ∨
    (x=0 ∧ k+1=b ∧ ((i=1 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=0))) ∨
    (0<x ∧ k+1=x ∧ ((i=z ∧ j=x) ∨ (i=x ∧ j=z) ∨ (i=z ∧ j=z))) ∨
    (0<x ∧ z+1<b ∧ i=z ∧ j=x ∧ k=x)))

theorem forget : (∃ p,Type3 b x z p i j k) ↔ Trio b x z i j k := by
  unfold Type3 Trio
  constructor
  · rintro ⟨_,h⟩;grind (splits := 15)
  rintro (a|⟨e,t⟩)
  · exact ⟨1,by grind⟩
  rcases t with h|⟨f,l,(d|d|d)⟩|⟨f,l,(d|d|d)⟩|d
  · exact ⟨1,by grind⟩
  · exact ⟨0,by grind⟩
  · exact ⟨1,by grind⟩
  · exact ⟨3,by grind⟩
  · exact ⟨1,by grind⟩
  · exact ⟨3,by grind⟩
  · exact ⟨1,by grind⟩
  exact ⟨1,by grind⟩

def row (b x : Nat) : List Record :=
  if x=0 then
    [(0,1,[0,1,0]),(0,1,[0,0,b-1]),(0,1,[1,0,b-1]),(0,1,[1,1,b-1]),(0,2,[1,1,b-1])]
  else
    [(x,x+1,[x,x+1,x]),(x,x+1,[x+1,x,x-1]),(x,x+1,[x,x+1,x-1]),
     (x,x+1,[x+1,x+1,x-1])] ++
      if x+2<b then [(x,x+1,[x+1,x,x])] else []

theorem rowFacts (hb : 5≤b) (hx : x+1<b) :
    (row b x).Nodup ∧ (row b x).length=(if x+2=b then 4 else 5) := by
  unfold row
  split
  · rename_i e;subst x
    simp [show (2 : Nat)≠b by omega]
  split <;> simp [List.nodup_cons] <;> grind

theorem rowSpec (hb : 5≤b) (hx : x+1<b) :
    (x,z,[i,j,k]) ∈ row b x ↔ x<z ∧ z<b ∧ Trio b x z i j k := by
  unfold row Trio
  split
  · rename_i e;subst x
    simp;grind
  split <;> simp <;> grind (splits := 15)

theorem rowFormat (h : (i,z,w) ∈ row b x) : i=x ∧ w.length=3 := by
  unfold row at h
  split at h
  · simp at h;rcases h with a|a|a|a|a <;> simp [a.1,a.2.2] <;> omega
  split at h <;> simp at h <;> grind

theorem rowIff (hb : 5≤b) (hx : x+1<b) (a : Record) :
    a ∈ row b x ↔ a.1=x ∧ a.1<a.2.1 ∧ Shows b 3 5 a := by
  rcases a with ⟨i,z,w⟩
  suffices f : ∀ j k l,(x,z,[j,k,l]) ∈ row b x ↔ x<z ∧ Shows b 3 5 (x,z,[j,k,l]) by
    constructor
    · intro t
      obtain ⟨e,l⟩ := rowFormat t
      subst i
      match w with
      | [a,c,d] => exact ⟨rfl,(f a c d).mp t⟩
      | [] | [_] | [_,_] | _::_::_::_::_ => simp at l
    rintro ⟨e,d,h⟩
    change i=x at e
    subst i
    have g : w.length=3 := h.2.2.2.1
    match w with
    | [a,c,l] => exact (f a c l).mpr ⟨d,h⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at g
  intro j k l
  rw [rowSpec hb hx,←forget]
  constructor
  · rintro ⟨a,c,d⟩;exact ⟨a,(fiveIff hb a c).mpr d⟩
  rintro ⟨a,c⟩
  exact ⟨a,c.2.1,(fiveIff hb a c.2.1).mp c⟩

theorem earlier (hb : 5≤b) (j : Nat) (e : j+2≤b) :
    Card (fun a : Record => a.1<j ∧ a.1<a.2.1 ∧ Shows b 3 5 a) (5*j) := by
  induction j with
  | zero => rw [Nat.mul_zero];exact Card.empty (fun _ h => by have := h.1;omega)
  | succ i ih =>
    have t : Card (fun a : Record => a.1=i ∧ a.1<a.2.1 ∧ Shows b 3 5 a) 5 :=
      ⟨row b i,(rowFacts hb (by omega)).1,by rw [(rowFacts hb (by omega)).2,
          ite_eq_right (by omega)],rowIff hb (by omega)⟩
    rw [Nat.mul_succ]
    apply ((ih (by omega)).union t (by rintro _ ⟨l,_⟩ ⟨k,_⟩;omega)).change
    intro a
    constructor
    · rintro (⟨l,h⟩|⟨l,h⟩) <;> exact ⟨by omega,h⟩
    rintro ⟨l,h⟩
    by_cases a : a.1=i
    · exact .inr ⟨a,h⟩
    exact .inl ⟨by omega,h⟩

theorem tripleCount (hb : 5≤b) : Card (Shows b 3 5) (10*b-12) := by
  have t : Card (fun a : Record => a.1=b-2 ∧ a.1<a.2.1 ∧ Shows b 3 5 a) 4 :=
    ⟨row b (b-2),(rowFacts hb (by omega)).1,by rw [(rowFacts hb (by omega)).2,
         ite_eq_left (by omega)],rowIff hb (by omega)⟩
  have a := (earlier hb (b-2) (by omega)).union t (by rintro _ ⟨l,_⟩ ⟨k,_⟩;omega)
  rw [show 10*b-12=5*(b-2)+4+(5*(b-2)+4) by omega]
  apply double (by omega)
  apply a.change
  intro x
  constructor
  · rintro (⟨_,h⟩|⟨_,h⟩) <;> exact h
  rintro ⟨l,g⟩
  have := g.2.1
  by_cases k : x.1=b-2
  · exact .inr ⟨k,l,g⟩
  exact .inl ⟨by omega,l,g⟩

#print axioms tripleCount
end Ribbon.Farey.AltCount
