import FareyTernary

/-! One alternating side. Translating by the opposite odd period
reverses the sign of the difference on every column. -/
namespace Ribbon.Farey
open Overlap
set_option maxHeartbeats 8000000

variable {b x y h u v m i : Nat} {X Y : Word} {c d : Nat → Bool}

def dif (c : Nat → Bool) (v i : Nat) : Int :=
  ((c i).toNat : Int)-(c (i+v)).toNat

def bitPair (a f : Int) := -1≤a ∧ a≤1 ∧ -1≤f ∧ f≤1

def move (b : Nat) (k a f A F : Int) := bitPair a f ∧ bitPair A F ∧
  ((k=a-F ∧ f=A) ∨ (k=a-F+b ∧ f=A+1) ∨ (k=a-F-b ∧ f=A-1))

theorem unit (c : Nat → Bool) (v i : Nat) : -1≤dif c v i ∧ dif c v i≤1 := by
  unfold dif;cases c i <;> cases c (i+v) <;> decide

theorem subColumn (hb : 3≤b) (dx : Digits b X) (py : Period Y v)
    (p : Segment b X Y c d m) (hi : i+v<m) :
    move b ((X i : Int)-X (i+v)) (dif c v i) (dif d v i)
      (dif c v (i+1)) (dif d v (i+1)) := by
  have eq : (X i : Int)-X (i+v)=dif c v i-dif d v (i+1)+
      b*(dif d v i-dif c v (i+1)) := by
    have e := (p i (by omega)).1
    have t := (p (i+v) hi).1
    rw [py,show i+v+1=i+1+v by omega] at t
    unfold Column at e t
    unfold dif;grind
  have a := unit c v i
  have f := unit d v i
  have g := unit c v (i+1)
  have z := unit d v (i+1)
  unfold move bitPair
  have := dx i;have := dx (i+v)
  have q : -2≤dif d v i-dif c v (i+1) ∧ dif d v i-dif c v (i+1)≤2 := by omega
  rcases show dif d v i-dif c v (i+1)= -2 ∨ dif d v i-dif c v (i+1)= -1 ∨
      dif d v i-dif c v (i+1)=0 ∨ dif d v i-dif c v (i+1)=1 ∨
      dif d v i-dif c v (i+1)=2 by omega with t|t|t|t|t <;>
    rw [t] at eq <;> omega

theorem short3 {a f A F l r z t k : Int} (hb : 5≤b)
    (lo : -(b : Int)<k) (hi : k<(b : Int)) (ne : k≠0)
    (e : move b k a f A F) (d : move b (-k) A F l r) (g : move b k l r z t)
    (w : bitPair (a+z) (f+t)) : False := by
  unfold move bitPair at *
  rcases e.2.2 with e|e|e <;> rcases d.2.2 with d|d|d <;>
    rcases g.2.2 with g|g|g <;> omega

theorem five {a f A F l r z t p q s j k : Int} (hb : 4≤b)
    (lo : -(b : Int)<k) (hi : k<(b : Int)) (ne : k≠0)
    (e : move b k a f A F) (d : move b (-k) A F l r) (g : move b k l r z t)
    (u : move b (-k) z t p q) (v : move b k p q s j) : False := by
  unfold move bitPair at *
  rcases e.2.2 with e|e|e <;> rcases d.2.2 with d|d|d <;>
    rcases g.2.2 with g|g|g <;> try omega
  all_goals rcases u.2.2 with u|u|u <;> rcases v.2.2 with v|v|v <;> omega

theorem cycleTwo (p : Period X 2) (i : Nat) : X i=X (i%2) := (periodic_mod p i).symm

theorem unequalTwo (p : Primitive X 2) : X 0≠X 1 := by
  intro e
  apply p.varied (by decide)
  intro i
  rw [cycleTwo p.1 i]
  rcases Nat.mod_two_eq_zero_or_one i with a|a <;> rw [a] <;> first | rfl | exact e.symm

theorem difference (p : Period X 2) (odd : v%2=1) (i : Nat) :
    (X i : Int)-X (i+v) =
      if i%2=0 then (X 0 : Int)-X 1 else -((X 0 : Int)-X 1) := by
  rw [cycleTwo p i,cycleTwo p (i+v)]
  split
  · rw [show i%2=0 by omega,show (i+v)%2=1 by omega]
  rw [show i%2=1 by omega,show (i+v)%2=0 by omega]
  omega

theorem largeAlt (hb : 4≤b) (odd : v%2=1) (p : Primitive X 2) (q : Period Y v)
    (dx : Digits b X) (h : Segment b X Y c d m) : m≤v+4 := by
  by_cases hi : m≤v+4
  · exact hi
  have col (i) (r : i≤4) := subColumn (by omega) dx q h (show i+v<m by omega)
  have x := dx 0;have := dx 1;have := unequalTwo p
  have a := col 0 (by decide)
  have f := col 1 (by decide)
  have l := col 2 (by decide)
  have t := col 3 (by decide)
  have r := col 4 (by decide)
  rw [difference p.1 odd] at a f l t r
  exact (five hb (by omega) (by omega) (by omega) (k:=(X 0 : Int)-X 1) a f l t r).elim

theorem threeAlt (hb : 5≤b) (p : Primitive X 2) (q : Period Y 3)
    (dx : Digits b X) (h : Segment b X Y c d m) : m≤5 := by
  by_cases hi : m≤5
  · exact hi
  have col (i) (r : i≤2) := subColumn (by omega) dx q h (show i+3<m by omega)
  have x := dx 0;have := dx 1;have := unequalTwo p
  have a := col 0 (by decide)
  have f := col 1 (by decide)
  have l := col 2 (by decide)
  rw [difference p.1 (by decide : 3%2=1)] at a f l
  have z (w : Nat → Bool) : -1≤dif w 3 0+dif w 3 3 ∧ dif w 3 0+dif w 3 3≤1 := by
    have e : dif w 3 0+dif w 3 3=dif w 6 0 := by
      unfold dif
      simp only [Nat.reduceAdd];omega
    rw [e];exact unit w 6 0
  exact (short3 hb (by omega) (by omega) (by omega) (k:=(X 0 : Int)-X 1) a f l
    ⟨(z c).1,(z c).2,z d⟩).elim

#print axioms largeAlt
#print axioms threeAlt
end Ribbon.Farey
