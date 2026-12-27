import AltWeights

/-! Comparing the two occurrences of the first four high digits
forces one of two sequences of carry differences. -/
namespace Ribbon.Farey.AltCount
set_option maxHeartbeats 9000000

variable {b x z y l i j k p q s t : Nat}

def L (p q : Nat) : Int := (p/2 : Nat) - ((q/2 : Nat) : Int)
def D (p q : Nat) : Int := (p%2 : Nat) - ((q%2 : Nat) : Int)

theorem minus (hb : 4≤b) (hx : x<b) (hz : z<b)
    (e : Edge b x y p s) (f : Edge b z y q t) :
    move b ((x : Int)-z) (L p q) (D p q) (L s t) (D s t) := by
  obtain ⟨p4,s4,_,a,_,_⟩ := e
  obtain ⟨q4,t4,_,g,_,_⟩ := f
  have w : (x : Int)-z=L p q-D s t+b*(D p q-L s t) := by unfold L D;grind
  have a1 : bitPair (L p q) (D p q) := by unfold L D bitPair;omega
  have a2 : bitPair (L s t) (D s t) := by unfold L D bitPair;omega
  refine ⟨a1,a2,?_⟩
  unfold bitPair at a1 a2
  rcases show D p q-L s t=0 ∨ D p q-L s t=1 ∨ D p q-L s t= -1 ∨
      D p q-L s t=2 ∨ D p q-L s t= -2 by omega with h|h|h|h|h <;>
      rw [h] at w <;> omega

theorem fourDiff {a f A F l r z t p q k : Int} (hb : 4≤b)
    (lo : -(b : Int)<k) (hi : k<0)
    (e : move b k a f A F) (d : move b (-k) A F l r) (g : move b k l r z t)
    (u : move b (-k) z t p q) :
    (k= -1 ∧ a= -1 ∧ f=1 ∧ A=1 ∧ F=0 ∧ l=0 ∧ r=0 ∧ z=0 ∧ t=1 ∧ p=1 ∧ q= -1) ∨
    (b=4 ∧ k= -2 ∧ a=1 ∧ f=0 ∧ A=1 ∧ F= -1 ∧ l= -1 ∧ r= -1 ∧ z= -1 ∧ t=1 ∧ p=0 ∧ q=1) := by
  unfold move bitPair at *
  rcases e.2.2 with e|e|e <;> rcases d.2.2 with d|d|d <;>
    rcases g.2.2 with g|g|g <;> try omega
  all_goals rcases u.2.2 with u|u|u <;> omega

/-- The state at the end of the prefix in the first copy
is the start of the free tail. Its target is the initial state
of the second copy. -/
def Shared (b x z p q r f l i j k : Nat) :=
  ∃ a c d A C D,
    Edge b x l p a ∧ Edge b z l q A ∧
    Edge b z i a c ∧ Edge b x i A C ∧
    Edge b x j c d ∧ Edge b z j C D ∧
    Edge b z k d r ∧ Edge b x k D f

def Pattern (b x z p q r f l i j k : Nat) :=
  (z=x+1 ∧ p=1 ∧ q=2 ∧ r=2 ∧ f=1 ∧
    ((z+1<b ∧ l=x ∧ i=x ∧ j=z ∧ k=z) ∨
     (0<x ∧ l=z ∧ i=z ∧ j=x ∧ k=x) ∨
     (0<x ∧ z+1<b ∧ l=x ∧ i=z ∧ j=z ∧ k=x) ∨
     (0<x ∧ z+1<b ∧ l=z ∧ i=x ∧ j=x ∧ k=z))) ∨
  (b=4 ∧ x=0 ∧ z=2 ∧ p=2 ∧ q=0 ∧ r=3 ∧ f=2 ∧ l=3 ∧ i=1 ∧ j=1 ∧ k=3) ∨
  (b=4 ∧ x=1 ∧ z=3 ∧ p=3 ∧ q=1 ∧ r=1 ∧ f=0 ∧ l=0 ∧ i=2 ∧ j=2 ∧ k=0)

theorem restrict {r f : Nat} (hb : 4≤b) (lt : x<z) (hz : z<b)
    (w : Shared b x z p q r f l i j k) : Pattern b x z p q r f l i j k := by
  obtain ⟨a,c,d,A,C,G,e1,e2,e3,e4,e5,e6,e7,e8⟩ := w
  have hx : x<b := by omega
  have t := minus hb hx hz e1 e2
  have u := minus hb hz hx e3 e4
  have v := minus hb hx hz e5 e6
  have w := minus hb hz hx e7 e8
  rw [show (z : Int)-x= -((x : Int)-z) by omega] at u w
  have diff := fourDiff hb (by omega) (by omega) t u v w
  clear t u v w
  have hp := e1.1;have hq := e2.1
  have ha := e1.2.1;have hA := e2.2.1
  have hc := e3.2.1;have hC := e4.2.1
  have hd := e5.2.1;have hG := e6.2.1
  have hr := e7.2.1;have hf := e8.2.1
  unfold D L at diff
  unfold Pattern
  rcases diff with e|e
  · left
    have h : p=1 ∧ q=2 ∧ r=2 ∧ f=1 ∧ z=x+1 ∧ a=A+2 ∧ A≤1 ∧ c=C ∧ d=G+1 ∧ G%2=0 := by omega
    clear e
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,small,rfl,rfl,even⟩ := h
    rcases show A=0 ∨ A=1 by omega with rfl|rfl <;>
      rcases show G=0 ∨ G=2 by omega with rfl|rfl <;>
      rcases show c=0 ∨ c=1 ∨ c=2 ∨ c=3 by omega with rfl|rfl|rfl|rfl <;>
      simp [Edge,col] at e1 e2 e3 e4 e5 e6 e7 e8 ⊢ <;> omega
  right
  obtain ⟨rfl,h⟩ : b=4 ∧ z=x+2 := by omega
  subst z
  have t : p=q+2 ∧ q≤1 ∧ a=2 ∧ A=1 ∧ c=0 ∧ C=3 ∧ d=1 ∧ G=2 ∧ r=f+1 ∧ f%2=0 := by omega
  clear e
  obtain ⟨rfl,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := t
  rcases show q=0 ∨ q=1 by omega with rfl|rfl <;>
    rcases show f=0 ∨ f=2 by omega with rfl|rfl <;>
    simp [Edge,col] at e1 e2 e3 e4 e5 e6 e7 e8 ⊢ <;> omega

#print axioms restrict
end Ribbon.Farey.AltCount
