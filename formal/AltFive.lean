import AltDistinct

/-! At high period three there are five columns for b≥5.
Two different initial states can give the same pair of words. -/
namespace Ribbon.Farey.AltCount
set_option maxHeartbeats 40000000
set_option maxRecDepth 4096

variable {b x z i j k p q r s a f t : Nat}

def low (p q : Nat) := q/2=p%2 ∨ (p=2 ∧ q=2)
def high (p q : Nat) := q/2=p%2 ∨ (p=1 ∧ q=1)
instance (p q) : Decidable (low p q) := by unfold low;infer_instance
instance (p q) : Decidable (high p q) := by unfold high;infer_instance

theorem Edge.lowHigh (_hb : 5≤b) (hx : x<b) (e : Edge b x y p q) :
    (x+1<b → low p q) ∧ (0<x → high p q) := by
  obtain ⟨a,d,g,t⟩ := e
  unfold col at t
  rcases show p=0 ∨ p=1 ∨ p=2 ∨ p=3 by omega with rfl|rfl|rfl|rfl <;>
    rcases show q=0 ∨ q=1 ∨ q=2 ∨ q=3 by omega with rfl|rfl|rfl|rfl <;>
      simp [low,high] at t ⊢ <;> omega

def key (p q s t : Nat) := L p q-D s t+5*(D p q-L s t)

theorem reduce {d : Int} (hb : 5≤b) (lt : d<0) (l : -(b : Int)<d)
    (z : move b d (L p q) (D p q) (L s t) (D s t)) :
    key p q s t = (if -2≤d then d else d+b-5) ∧ -5<key p q s t ∧ key p q s t<0 := by
  unfold key
  unfold move bitPair at z
  split <;> omega

set_option synthInstance.maxSize 4000 in
theorem finite : ∀ p l t r s a : Fin 4,
    low p l → high l t → low t r → high r s → low s a →
    -5<key p r l s → key p r l s<0 → key p r l s=key s l a t →
      (p.val=0 ∧ l.val=1 ∧ t.val=2 ∧ r.val=0 ∧ s.val=0 ∧ a.val=1) ∨
      (p.val=0 ∧ l.val=1 ∧ t.val=2 ∧ r.val=2 ∧ s.val=1 ∧ a.val=3) ∨
      (p.val=1 ∧ l.val=2 ∧ t.val=1 ∧ r.val=2 ∧ s.val=0 ∧ a.val=1) ∨
      (p.val=1 ∧ l.val=3 ∧ t.val=2 ∧ r.val=0 ∧ s.val=0 ∧ a.val=0) ∨
      (p.val=1 ∧ l.val=3 ∧ t.val=2 ∧ r.val=1 ∧ s.val=2 ∧ a.val=1) ∨
      (p.val=1 ∧ l.val=3 ∧ t.val=2 ∧ r.val=2 ∧ s.val=0 ∧ a.val=1) ∨
      (p.val=1 ∧ l.val=3 ∧ t.val=2 ∧ r.val=2 ∧ s.val=1 ∧ a.val=2) ∨
      (p.val=1 ∧ l.val=3 ∧ t.val=3 ∧ r.val=2 ∧ s.val=1 ∧ a.val=3) ∨
      (p.val=2 ∧ l.val=1 ∧ t.val=2 ∧ r.val=2 ∧ s.val=0 ∧ a.val=1) ∨
      (p.val=3 ∧ l.val=3 ∧ t.val=2 ∧ r.val=2 ∧ s.val=0 ∧ a.val=0) ∨
      (p.val=3 ∧ l.val=3 ∧ t.val=3 ∧ r.val=2 ∧ s.val=0 ∧ a.val=1) := by
  decide +kernel

def Five (b x z p i j k : Nat) :=
   ∃ l t r s a,Edge b x i p l ∧ Edge b z j l t ∧ Edge b x k t r ∧
      Edge b z i r s ∧ Edge b x j s a

def Type3 (b x z p i j k : Nat) :=
  (x=0 ∧ z=2 ∧ p=1 ∧ i=1 ∧ j=1 ∧ k+1=b) ∨
  (z=x+1 ∧ (
    (p=1 ∧ i=x ∧ j=z ∧ k=x) ∨
    (x=0 ∧ k+1=b ∧ ((p=0 ∧ i=1 ∧ j=1) ∨ (p=1 ∧ i=1 ∧ j=0) ∨
                            (p=3 ∧ i=0 ∧ j=0))) ∨
    (0<x ∧ k+1=x ∧ ((p=1 ∧ i=z ∧ j=x) ∨ (p=3 ∧ i=x ∧ j=z) ∨
                         (i=z ∧ j=z ∧ (p=1 ∨ (p=0 ∧ z+1<b))))) ∨
    (0<x ∧ z+1<b ∧ p=1 ∧ i=z ∧ j=x ∧ k=x)))

theorem fiveType (hb : 5≤b) (lt : x<z) (hz : z<b)
    (h : Five b x z p i j k) : Type3 b x z p i j k := by
  obtain ⟨l,t,r,s,a,h1,h2,h3,h4,h5⟩ := h
  have hx : x<b := by omega
  have e1 := reduce hb (d:=(x:Int)-z) (by omega) (by omega) (minus (by omega) hx hz h1 h4)
  have e2 := reduce hb (d:=(x:Int)-z) (by omega) (by omega) (minus (by omega) hx hz h5 h2)
  have v := finite ⟨_,h1.1⟩ ⟨_,h2.1⟩ ⟨_,h3.1⟩ ⟨_,h4.1⟩ ⟨_,h5.1⟩ ⟨_,h5.2.1⟩
    ((h1.lowHigh hb hx).1 (by omega)) ((h2.lowHigh hb hz).2 (by omega))
    ((h3.lowHigh hb hx).1 (by omega)) ((h4.lowHigh hb hz).2 (by omega))
    ((h5.lowHigh hb hx).1 (by omega)) e1.2.1 e1.2.2 (e1.1.trans e2.1.symm)
  dsimp only at v
  clear e1 e2
  unfold Type3
  rcases v with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    simp [Edge,col] at h1 h2 h3 h4 h5 ⊢ <;> omega

#print axioms fiveType
end Ribbon.Farey.AltCount
