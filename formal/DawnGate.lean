import GaugeWords
import MarkerHit

namespace DecimalRead.Back
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- Codes 0..3 mean fixed width and 4..25 mean growth.
In either case the low bit is the low carry. The other component
is a signed high offset plus one. Codes 26,27 start a row. -/
def digit (j : Nat) := if j<4 then j/2 else (j-4)/2
def wide (j : Nat) := if j<4 then 1 else 10
def lab (j : Nat) := if j<26 then j else if j=26 then 2 else 6

def raw : Nat → Nat
  | 0 => 0x2610026300241002430022100223002010020378540001e3001c1001c3001a1001a300181001830016100163
  | 1 => 0x26100263002410024300221002230020100203001e1001e3001c1001c3001a1001a30018100183001610016300141
  | 2 => 0x14200120001220010000102000e0000e2000c0000c2000a0000a20008000082000600006200040000420002000022
  | 3 => 0x120001220010000102000e0000e2000c0000c2000a050ca2000800008200060000620004000042000200002200000
  | 4 => 0x14400277002550023300211001ef001cd001ab0018900167
  | 5 => 0x277002550023300211001ef001cd001ab001890016700145
  | 6 => 0x1449dd58955368cd14844f27bcd0734ae6ac8c6246a59c4800026
  | 7 => 0x277955368cd14844f27bcd0734ae6ac8c6246a59c485142600159
  | 8 => 0x1449dd58955368cd14844f27bcd0734ae6ac8c6246a59c480002600000
  | 9 => 0x277955368cd14844f27bcd0734ae6ac8c6246a59c48514260015900000
  | 10 => 0x1449dd58955368cd14844f27bcd0734ae6ac8c6246a59c48000260000000000
  | 11 => 0x277955368cd14844f27bcd0734ae6ac8c6246a59c4851426001590000000000
  | 12 => 0x1449dd58955368cd14844f27bcd0734ae6ac8c6246a59c4800026000000000000000
  | 13 => 0x277955368cd14844f27bcd0734ae6ac8c6246a59c485142600159000000000000000
  | 14 => 0x1449dd58955368cd14844f27bcd0734ae6ac8c6246a59c480002600000000000000000000
  | 15 => 0x277955368cd14844f27bcd0734ae6ac8c6246a59c48514260015900000000000000000000
  | 16 => 0x1449dd58955368cd14844f27bcd0734ae6ac8c6246a59c48000260000000000000000000000000
  | 17 => 0x277955368cd14844f27bcd0734ae6ac8c6246a59c4851426001590000000000000000000000000
  | 18 => 0x1449dd58955368cd14844f27bcd0734ae6ac8c6246a59c4800026000000000000000000000000000000
  | 19 => 0x277955368cd14844f27bcd0734ae6ac8c6246a59c485142600159000000000000000000000000000000
  | 20 => 0x1449dd58955368cd14844f27bcd0734ae6ac8c6246a59c480002600000000000000000000000000000000000
  | 21 => 0x277955368cd14844f27bcd0734ae6ac8c6246a59c48514260015900000000000000000000000000000000000
  | 22 => 0x1449dd58955368cd14844f27bcd0734ae6ac8c6246a59c48000260000000000000000000000000000000000000000
  | 23 => 0x277955368cd14844f27bcd0734ae6ac8c6246a59c4851426001590000000000000000000000000000000000000000
  | 24 => 0x1580013600114000f2000d0000ae0008c0006a0004800026000000000000000000000000000000000000000000000
  | 25 => 0x13600114000f2000d0000ae0008c0006a000480002600159000000000000000000000000000000000000000000000
  | 26 => 0x14200120001220010000102000e0000e2000c0000c2000a0000a20008000082000600006200040000420000000000
  | 27 => 0x14400277002550023300211001ef001cd001ab001890016700000
  | _ => 0

/-- Two ten-bit fields. A nonzero field packs (input sum + 1)
and the next inward code. -/
def moves (j r : Nat) := raw j >>> (20*r) &&& 1048575
def edge (z m : Nat) := z%1024=m ∨ z/1024=m
def entry (q j : Nat) := 32*(q+1)+j

def localTest (u q h : Nat) : Bool :=
  let j := lab u
  let d := wide j
  let total := q+10*digit j+1
  let charge := 10+d*h
  let a := total-charge
  let f := q+j%2
  let z := moves u (h+f%10)
  let v := entry q ((if j<4 then 0 else 4)+2*a+f/10)
  decide (total < charge ∨ a>d ∨ (26≤u ∧ (q=0 ∨ h=0)) ∨ z%1024=v ∨ z/1024=v)

theorem checked : each 28 (fun u => each 19 (fun q => each 10 (localTest u q))) = true :=
  by decide +kernel

theorem use_entry {r : Nat}
    (uj : lab u = j) (ub : u<28) (qb : q<19) (hb : h<10)
    (ba : a ≤ wide j) (nz : 26≤u → 0<q ∧ 0<h)
    (eq : q+10*digit j+1=10+wide j*h+a)
    (key : k=(if j<4 then 0 else 4)+2*a+(q+j%2)/10)
    (out : r=h+(q+j%2)%10) :
    edge (moves u r) (entry q k) := by
  have p := extract (extract (extract checked ub) qb) hb
  have ne : ¬(26≤u ∧ (q=0 ∨ h=0)) := by rintro ⟨t,v⟩; have := nz t; omega
  rw [out,key]
  simp only [localTest,uj] at p
  have p := of_decide_eq_true p
  rw [show q+10*digit j+1-(10+wide j*h)=a by omega] at p
  exact ((p.resolve_left (by omega)).resolve_left (by omega)).resolve_left ne

def hi (x i : Nat) := if G x=0 then 1-upper ten x i
  else 1+high ten (T x) i-upper ten x i
def baseKey (x : Nat) := if G x=0 then 0 else 4
def tag (x i : Nat) := baseKey x+2*hi x i+lower ten x i
def gate (x i : Nat) := if i=0 then (if G x=0 then 26 else 27) else tag x i

theorem start (hx : 0<x) : hi x 0=1 := by
  rcases Middle.bit ten (n:=x) (j:=0) with a|a
  · simp [hi,G,a]
  · have u := (Middle.grows ten x hx).2 a
    simp [hi,G,T,a,u]

theorem label (hx : 0<x) (i : Nat) : lab (gate x i)=tag x i ∧ gate x i<28 := by
  by_cases h : i=0
  · subst i
    rcases Middle.bit ten (n:=x) (j:=0) with a|a <;>
      simp [gate,tag,baseKey,G,a,start hx,lab,show lower ten x 0=0 from rfl]
  have r : high ten (T x) i <10 := Middle.small ten _ _
  have b : lower ten x i≤1 := Middle.bit_bound ten _ _
  have le : tag x i<26 := by unfold tag baseKey hi; split <;> omega
  simp [gate,h,lab,le,show tag x i<28 by omega]

theorem parts (x i : Nat) :
    digit (tag x i)=hi x i ∧ tag x i%2=lower ten x i ∧
    (if tag x i<4 then 0 else 4)=baseKey x ∧
    wide (tag x i)=(if G x=0 then 1 else 10) := by
  have b : lower ten x i≤1 := Middle.bit_bound ten _ _
  unfold digit tag wide baseKey hi
  split <;> split <;> omega

theorem real (hx : 0<x) (i : Nat) :
    edge (moves (gate x i) (pair ten (T x) i))
      (entry (pair ten x i) (gate x (i+1))) := by
  have r : high ten (T x) i <10 := Middle.small ten _ _
  have s : high ten (T x) (i+1) <10 := Middle.small ten _ _
  have m := label hx i
  have a := parts x i
  apply use_entry (j:=tag x i) (a:=hi x (i+1)) m.1 m.2 (qBound x i) r
  · rw [a.2.2.2]
    unfold hi
    split <;> omega
  · intro nc
    have e : i=0 := by
      by_cases b : i=0
      · exact b
      rw [gate,ite_eq_right b] at nc
      have t : lower ten x i ≤ 1 := Middle.bit_bound ten _ _
      unfold tag baseKey hi at nc
      split at nc <;> omega
    subst i
    exact ⟨sumPos hx,headPos (pos hx)⟩
  · rw [a.1,a.2.2.2]
    have c := Guard.Budget.col x i hx
    have u := hiBound x i
    have v := hiBound x (i+1)
    unfold hi G T
    rcases Middle.bit ten (n:=x) (j:=0) with g|g <;>
      simp only [g,Nat.add_zero,Nat.one_ne_zero,↓reduceIte] at c ⊢ <;> omega
  · rw [a.2.2.1,a.2.1,←(lowEq x i).1]
    simp [gate,tag]
  · rw [a.2.1,←(lowEq x i).2]
    exact Nat.add_comm _ _

end DecimalRead.Back
