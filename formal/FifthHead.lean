import FifthLane

/-! The first two pairs in a streak of tight gaps. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

theorem zeroWord (w : Lane b x y t 0 0 h d) : d=0 ∧ y=x*2^t+h := by
  induction t generalizing y h d with
  | zero => cases w;simp
  | succ t ih =>
    obtain ⟨u,a,f,p,q,k,l,i,m,V,E,eq⟩ := w.last
    have := E.bits
    have aa : a=0 := by omega
    have ff : f=0 := by omega
    have kk : k=0 := by omega
    have ll : l=0 := by omega
    subst a f k l
    have prev := ih V
    have mm : m=0 := by have := E.1;unfold Gate Out at this;omega
    subst m
    simp only [Cell,Nat.mul_zero] at E
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega

theorem oneWord (w : Lane b x y (t+1) 1 0 h d) :
    (d=0 ∧ y+1=b ∧ y+b=x*2^(t+1)+h) ∨ (d=1 ∧ y+2*b=x*2^(t+1)+h) := by
  obtain ⟨u,a,f,p,q,k,l,i,m,V,E,eq⟩ := w.last
  have := E.bits
  have aa : a=0 := by omega
  have ff : f=0 := by omega
  have kk : k=1 := by omega
  have ll : l=0 := by omega
  subst a f k l
  have prev := zeroWord V
  rw [Nat.pow_succ,←Nat.mul_assoc]
  rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;>
    simp only [Cell,Gate,Out,Nat.mul_zero,Nat.mul_one] at E <;> omega

/-- Only two kinds of first carry word survive. -/
def Head (r s t y : Nat) (c : Port) : Prop :=
  c.f=0 ∧ c.j=1 ∧ c.z+1=y+c.i ∧
    ((y=1 ∧ c.a+1=2^t ∧ ((s=1 ∧ t=r+2) ∨ (s=3 ∧ t=r+1))) ∨
     (2≤y ∧ c.a+2=y ∧ ((s=1 ∧ t=r+3) ∨ (s=2 ∧ t=r+2))))

theorem Edge.first (w : Edge b r X Y) (band : Band b r) :
    ∃ t c, Feed b t X Y c ∧ Head r X.s t Y.s c := by
  obtain ⟨vs,_,_,hs⟩ := w.start
  obtain ⟨ve,_,_,he⟩ := w.stop
  obtain ⟨t,⟨_,_,c,F,C,E,G,O⟩,ts⟩ := w.best
  have hs' := vs.1
  have he' := ve.1
  have total := band.exactB
  have size := band.size
  have bb : c.a<2^t ∧ c.i≤1 := by
    obtain ⟨p,_,_,_,pair,_⟩ := F
    have := pair.bounds
    omega
  have jj : c.j=1 := by
    rcases O with ⟨j,_⟩|⟨j,_⟩
    · rw [j,Nat.mul_zero] at E;omega
    · exact j
  rw [jj,Nat.mul_one] at E
  refine ⟨t,c,F,C,jj,by omega,?_⟩
  unfold credit at ts
  rcases (show X.s=1 ∨ X.s=2 ∨ X.s=3 by omega) with xs|xs|xs <;>
      rw [xs] at E ts ⊢ <;>
      by_cases hy : 2≤Y.s <;> simp [hy] at ts <;>
      first
      | (have ht : t=r+3 := by omega); rw [ht,Nat.pow_add] at E bb ⊢;omega
      | (have ht : t=r+2 := by omega); rw [ht,Nat.pow_add] at E bb ⊢;omega
      | (have ht : t=r+1 := by omega); rw [ht,Nat.pow_add] at E bb ⊢;omega

theorem topNear (w : Lane b x y t a 0 h d) (full : a+1=2^t)
    (len : 2≤t) (hb : 31≤b) (cap : x≤b+6) : x+1=b := by
  match t with
  | 0 | 1 => omega
  | t+2 =>
    induction t generalizing y a h d with
    | zero =>
      obtain ⟨u,A,F,H,D,k,l,j,m,p,e,eq⟩ := w.last
      obtain ⟨v,S,G,T,R,o,i,f,r,q,g,eq'⟩ := p.last
      cases q
      have := p.bounds
      have := e.bits
      have := g.bits
      have ko : o=1 := by omega
      have kr : k=1 := by omega
      have ic : i=0 := by omega
      subst o k i
      have eg := e.1
      rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;>
        simp only [Gate,Out,Cell,Nat.mul_one,Nat.mul_zero] at g eg <;> omega
    | succ t ih =>
      obtain ⟨u,A,F,H,D,k,l,j,m,p,e,eq⟩ := w.last
      have := p.bounds
      have := e.bits
      have zero : F=0 := by omega
      subst F
      rw [Nat.pow_succ] at full
      exact ih p (by omega) (by omega)

def Drop (b t y : Nat) (p : Port) : Prop :=
  p.a+1=2^t ∧ p.f=0 ∧ p.j=1 ∧
    ((y=0 ∧ p.i=0 ∧ p.z+1=b) ∨ (y=1 ∧ p.i=1 ∧ p.z=0))

theorem Pair.top (w : Pair b t x y c p) (hb : 31≤b) (len : 2≤t)
    (low : c.f=0) (full : c.a+1=2^t) (cap : x≤b+6)
    (j : c.j=1) (z : c.z=c.i) : x+1=b ∧ Drop b t y p := by
  obtain ⟨u,lane,G,E,H⟩ := w
  rw [low] at lane
  have first := topNear lane full len hb cap
  have := (lane.top full rfl (by omega)).1 first
  have := G.bits
  have last : p.j=1 := by unfold Gate Out at G;omega
  rw [last,Nat.mul_one] at E
  unfold Drop
  rcases (show c.i=0 ∨ c.i=1 by omega) with A|A <;>
    simp only [Gate,Out,A,Nat.mul_one,Nat.mul_zero] at G H <;> omega

end MersenneRate
