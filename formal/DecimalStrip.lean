import StripDigits
import StripMerge

/-! Six observations, counting from a gain of one digit. Both the
integers and the chosen distances from the ends may differ. -/
namespace DecimalStrip
open Middle (next)
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

def readings (x j n : Nat) := (List.range n).map fun t => observed (O x t) j

theorem entry {x y j k n i : Nat} (h : readings x j n=readings y k n)
    (hi : i<n) : observed (O x i) j=observed (O y i) k := by
  have eq := congrArg (fun l => l[i]?) h
  simpa only [readings,List.getElem?_map,List.getElem?_range,hi,↓reduceIte,
    Option.map_some,Option.some.injEq] using eq

theorem six {x y j k : Nat} (hx : 0<x) (hy : 0<y) (a : j+2≤W x) (b : k+2≤W y)
    (g : W (next 10 x)=W x+1) (h : readings x j 6=readings y k 6) :
    (∀ i, 1≤i → i≤6 → X x j i=X y k i) ∧
    (∀ i, 1≤i → i<6 → cut (O x i) (j+1)=cut (O y i) (k+1)) := by
  have steps (i : Nat) (hi : i<6) : Track (D x) (X x j) (X y k) i :=
    recorded hx hy a b (entry h hi)
  have first : D x 0 = 10 := by
    have e := (Middle.grows ten x hx).1
    have q : Middle.upper ten x 0=1 := by unfold W at g; omega
    change factor x=10
    simp only [factor,q,↓reduceIte]
  obtain ⟨n,hn,last⟩ := next_gain hx 1
  have start : X x j 1 = X y k 1 :=
    between (j:=0) (n:=n) (fun i _ le => steps i (by omega)) first last
  have eq (i : Nat) (lo : 1≤i) (hi : i≤6) : X x j i = X y k i := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases z : i=0
      · subst i; exact start
      obtain ⟨bit,s,m,r,t,e,f⟩ := steps i (by omega)
      rw [←ih (by omega) (by omega)] at f
      exact (deterministic bit e f).2
  refine ⟨eq,?_⟩
  intro i lo hi
  have e := true_move (x:=O x i) (j:=j) (Nat.le_trans a (room hx i))
  have f := true_move (x:=O y i) (j:=k) (Nat.le_trans b (room hy i))
  have obs := entry h hi
  simp only [observed,Prod.mk.injEq] at obs
  have same := eq i lo (by omega)
  unfold X at same
  rw [←obs.1,←obs.2.1,←obs.2.2,←same] at f
  exact (deterministic (factor_cases _) e f).1

theorem nine {x y j k : Nat} (hx : 0<x) (hy : 0<y) (a : j+2≤W x) (b : k+2≤W y)
    (h : readings x j 9=readings y k 9) :
    (∀ i, 1≤i → i≤9 → X x j i=X y k i) ∧
    (∀ i, 1≤i → i<9 → cut (O x i) (j+1)=cut (O y i) (k+1)) := by
  have steps (i : Nat) (hi : i<9) : Track (D x) (X x j) (X y k) i :=
    recorded hx hy a b (entry h hi)
  obtain ⟨i,r,le,hi,g,z⟩ := twice hx
  have eq := two_gains steps le hi g z
  refine ⟨eq,?_⟩
  intro t lo lt
  have e := true_move (x:=O x t) (j:=j) (Nat.le_trans a (room hx t))
  have f := true_move (x:=O y t) (j:=k) (Nat.le_trans b (room hy t))
  have obs := entry h lt
  simp only [observed,Prod.mk.injEq] at obs
  have same := eq t lo (by omega)
  unfold X at same
  rw [←obs.1,←obs.2.1,←obs.2.2,←same] at f
  exact (deterministic (factor_cases _) e f).1

theorem eight :
    W 1555000=7 ∧ W 1655000=7 ∧
    readings 1555000 1 8=readings 1655000 1 8 ∧
    X 1555000 1 1=⟨10,11⟩ ∧ X 1655000 1 1=⟨12,11⟩ ∧
    readings 1555000 1 9≠readings 1655000 1 9 := by decide +kernel

theorem five :
    W 9060001=7 ∧ W 9160001=7 ∧ W (next 10 9060001)=8 ∧
    readings 9060001 1 5=readings 9160001 1 5 ∧
    X 9060001 1 1=⟨1,6⟩ ∧ X 9160001 1 1=⟨2,7⟩ ∧
    readings 9060001 1 6≠readings 9160001 1 6 := by decide +kernel

#print axioms DecimalStrip.nine
#print axioms DecimalStrip.eight
#print axioms DecimalStrip.six
#print axioms DecimalStrip.closed
#print axioms DecimalStrip.five
end DecimalStrip
