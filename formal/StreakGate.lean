import StreakGraph
/-! The 44 cut labels in the two independent decimal replays. -/
namespace DecimalStreak
open DecimalStrip (O ten)
open Middle (upper lower next pair high low)
variable {x j q t u b h l : Nat}

structure Side where
  h : Nat
  c : Nat
  e : Nat

def Side.valid (s : Side) (g : Nat) :=
   g≤1 ∧ s.h≤9 ∧ s.c≤1 ∧ s.e≤1 ∧ (g=0 → s.h=0)

def edge44 (g : Nat) (s r : Side) (q h l : Nat) :=
   s.valid g ∧ r.valid g ∧ q≤18 ∧ h≤9 ∧ l≤9 ∧
   q+s.c=10*r.c+l ∧
   ((g=0 ∧ q+r.e=10*s.e+h) ∨
    (g=1 ∧ h=s.h ∧ q+r.e=10*s.e+r.h))

def gate (x j : Nat) : Side :=
  ⟨if upper ten x 0=1 then high ten (next 10 x) j else 0,lower ten x j,upper ten x j⟩

def liftGate (s : Side) : DecimalStrip.Gate := ⟨s.h+1-s.e,s.c⟩

theorem correct (x j : Nat) : liftGate (gate x j)=DecimalStrip.cut x j := rfl

theorem valid (x j : Nat) : (gate x j).valid (upper ten x 0) := by
  have a : high ten (next 10 x) j<10 := Middle.small ten _ _
  have c := Middle.either ten (n:=x) (j:=j)
  have e := Middle.bit ten (n:=x) (j:=j)
  unfold gate Side.valid
  rcases Middle.bit ten (n:=x) (j:=0) with g|g <;>
    simp [g] <;> omega

theorem equivalent (g : Nat) (s r : Side) (vs : s.valid g) (vr : r.valid g) :
    edge44 g s r q h l ↔
    DecimalStrip.Cell (if g=1 then 10 else 1) (liftGate s) (liftGate r) q h l ∧
       (g=1 → h=s.h) := by
  unfold edge44
  obtain ⟨g',a,b,c,d⟩ := vs
  obtain ⟨_,f,u,v,w⟩ := vr
  rcases show g=0 ∨ g=1 by omega with hg | hg
  · have p := d hg
    have m := w hg
    simp [hg,p,m,Side.valid,DecimalStrip.Cell,liftGate]
    omega
  · simp [hg,Side.valid,DecimalStrip.Cell,liftGate]
    omega

theorem cell (pos : 0<x) (j : Nat) :
    edge44 (upper ten x 0) (gate x j) (gate x (j+1)) (pair ten x j)
      (high ten (next 10 x) j) (low ten (next 10 x) j) := by
  rw [equivalent _ _ _ (valid x j) (valid x (j+1))]
  exact ⟨DecimalStrip.full_cell pos j,fun e => by simp [gate,e]⟩

theorem output_even
    (m : next 10 x = Ordinary.rev 10 (next 10 x)) (j : Nat) :
    pair ten (next 10 x) j % 2=0 := by
  have h : high ten (next 10 x) j=low ten (next 10 x) j :=
    congrArg (fun w => Middle.atPos w j) ((Ordinary.palindrome ten _).mp m).symm
  unfold pair
  omega

theorem high_bit (pos : 0<x) (j : Nat) :
    upper ten x j = (pair ten x j+upper ten x (j+1))/10 := by
  have e := Middle.full_high ten pos j
  have q : high ten (next 10 x) (j+upper ten x 0)<10 := Middle.small ten _ _
  omega

theorem forced (pos : 0<x) (hj : j≤t)
    (nines : ∀ d, j≤d → d<t → pair ten x d=9) (off : pair ten x t≠9) :
    upper ten x j=if 10≤pair ten x t then 1 else 0 := by
  have last : upper ten x t=if 10≤pair ten x t then 1 else 0 := by
    rw [high_bit pos]
    have a := Middle.bit ten (n:=x) (j:=t+1)
    have q : low ten x t<10 := Middle.small ten _ _
    have p : high ten x t<10 := Middle.small ten _ _
    unfold pair at *
    split <;> omega
  have step : ∀ i, j≤i → i≤t → upper ten x i=upper ten x t := by
    have aux : ∀ n i, j≤i → i+n=t → upper ten x i=upper ten x t := by
      intro n
      induction n with
      | zero =>
        intro i _ he
        rw [show i=t by omega]
      | succ n ih =>
        intro i w f
        rw [high_bit pos,nines i w (by omega),ih (i+1) (by omega) (by omega)]
        have a := Middle.bit ten (n:=x) (j:=t)
        omega
    exact fun i h v => aux (t-i) i h (by omega)
  exact (step j (by omega) hj).trans last
end DecimalStreak
