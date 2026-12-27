import RadixShift
import ImagePairs
import MiddleDigits

/-! The same strict target receives parents of two different widths.
The enumerations are exhaustive and have no repeats. -/
namespace TwoWidths
open Coded Ordinary PowerBases RadixShift ImagePairs
variable {b r : Nat} {hb : 1 < b}
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

def fiberAt (hb : 1 < b) (d N y : Nat) :=
  ∃ g : Fin N → Nat, Function.Injective g ∧
    (∀ i, Lychrel hb (g i)) ∧
    (∀ x, width b x = d ∧ x + rev b x = y ↔ ∃ i, g i = x)

def both (hb : 1 < b) (D n m y : Nat) :=
  width b y = D ∧ Lychrel hb y ∧
  fiberAt hb D n y ∧ fiberAt hb (D-1) m y ∧
  ∀ x, x + rev b x = y → width b x = D ∨ width b x = D-1

theorem cover {D n m y : Nat} (w : width b y = D) (s : Lychrel hb y)
    (f : fiberAt hb D n y) (g : fiberAt hb (D-1) m y) : both hb D n m y := by
  refine ⟨w,s,f,g,?_⟩
  intro x h
  change Middle.next b x = y at h
  have u := Middle.length_step hb x
  rw [← w]
  simp only [width_eq hb]
  rw [h] at u
  unfold Middle.width at u
  omega

def constant (b k : Nat) := List.replicate (k/2) (2*b-2)
def middle (hb : 1 < b) (k : Nat) : Word b :=
  if k%2 = 0 then [] else [digit hb true]

theorem band (hb : 1 < b) (k : Nat) :
    (middle hb k).length ≤ 1 ∧ span (middle hb k) (constant b k) = k ∧
    count b (constant b k) 0 = 1 ∧ image (middle hb k) (constant b k) = 2*(b^k-1) := by
  match k with
  | 0 => simp [middle,constant,span,count,image,mirrorSum,value,fromLow]
  | 1 =>
    simp [middle,constant,span,count,image,mirrorSum,value,fromLow,digit]
    omega
  | k+2 =>
    have ih := band hb k
    have m : middle hb (k+2) = middle hb k := by unfold middle; rw [show (k+2)%2 = k%2 by omega]
    have l : constant b (k+2) = (2*b-2)::constant b k := by
      rw [constant,constant,show (k+2)/2 = k/2+1 by omega,List.replicate_succ]
    have z : ways b 0 (2*b-2) = 1 := by unfold ways ImagePairs.start; omega
    obtain ⟨short,len,total,im⟩ := ih
    rw [m,l,count,z,total,image,len,im]
    refine ⟨short,?_,rfl,?_⟩
    · unfold span at *
      rw [List.length_cons]
      omega
    · have pos := Nat.pow_pos (n:=k) (by omega : 0 < b)
      have more := Nat.pow_pos (n:=k+2) (by omega : 0 < b)
      unfold layer
      apply Int.ofNat_inj.mp
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      repeat rw [Int.ofNat_sub (by omega)]
      simp only [Int.natCast_mul, Int.natCast_pow,Int.pow_add]
      grind -verbose

def target (b k : Nat) := (stage b k 1).num b 0
def long (b k : Nat) := 1::0::(2*b-2)::(2*b-3)::constant b k
def short (b k : Nat) := (b+1)::(b-1)::(b-3)::constant b (k+1)

theorem longCard (lo : 4 ≤ b) (k : Nat) : count b (long b k) 1 = 2 := by
  have hb : 1 < b := by omega
  have a : ways b 1 1 = 1 := by unfold ways ImagePairs.start; omega
  have z : ways b 0 0 = 1 := by unfold ways ImagePairs.start; omega
  have f : ways b 0 (2*b-2) = 1 := by unfold ways ImagePairs.start; omega
  have g : ways b 0 (2*b-3) = 2 := by unfold ways ImagePairs.start; omega
  simp only [long,count,a,z,f,g,(band hb k).2.2.1]

theorem shortCard (lo : 4 ≤ b) (k : Nat) :
    count b (short b k) 1 = b*(b-2)^2 := by
  have hb : 1 < b := by omega
  have a : ways b 1 (b+1) = b-2 := by unfold ways ImagePairs.start; omega
  have z : ways b 0 (b-1) = b := by unfold ways ImagePairs.start; omega
  have f : ways b 0 (b-3) = b-2 := by unfold ways ImagePairs.start; omega
  simp only [short,count,a,z,f,(band hb (k+1)).2.2.1]
  grind -verbose

theorem spanCons {m : Word b} {q : Nat} {qs : List Nat} :
    span m (q::qs) = span m qs + 2 := by simp [span]; omega

local macro "sum_edge" : tactic =>
  `(tactic| (apply Int.ofNat_inj.mp
             simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.pow_add]
             grind -verbose))

theorem longImage (lo : 4 ≤ b) (k : Nat) :
    image (middle hb k) (long b k) = target b k := by
  have pos := Nat.pow_pos (n:=k) (by omega : 0 < b)
  have bandEq := band hb k
  simp only [long,image,spanCons,bandEq.2.1,bandEq.2.2.2,layer]
  simp [target,stage,Frame.num,Frame.calc,Frame.run,Frame.turn,PowerBases.read,
    readAppend,readRun hb,size,Nat.pow_add]
  sum_edge

theorem shortImage (lo : 4 ≤ b) (k : Nat) :
    image (middle hb (k+1)) (short b k) = target b k := by
  have pos := Nat.pow_pos (n:=k) (by omega : 0 < b)
  have next := Nat.mul_pos pos (show 0 < b by omega)
  have bandEq := band hb (k+1)
  simp only [short,image,spanCons,bandEq.2.1,bandEq.2.2.2,layer]
  simp [target,stage,Frame.num,Frame.calc,Frame.run,Frame.turn,PowerBases.read,
    readAppend,readRun hb,size,Nat.pow_add]
  sum_edge

theorem tall (hb : 1 < b) (lo : 4 ≤ b) (eq : b = 2^(r+1)) (k : Nat) :
    both hb (8+k) 2 (b*(b-2)^2) (target b k) := by
  have safe : Lychrel hb (target b k) := stageSafe eq 0 k
  have len := (actual hb (stageOk (by decide : 0 < 1) hb k) 0).2.2.2
  have w : width b (target b k) = 8+k := by
    unfold target
    rw [len]
    simp [stage,size]
    omega
  apply cover w safe
  · have a := fiber hb (band hb k).1 (long b k) (by rw [longCard lo]; decide)
      (by simp [long,oddSum]) (by rw [longImage lo]; exact safe)
    have v : span (middle hb k) (long b k) = 8+k := by
      simp only [long,spanCons,(band hb k).2.1]
      omega
    rw [v,longImage lo,longCard lo] at a
    exact a
  · have pos : 0 < b*(b-2)^2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have odd : (b+1)%2=1 := by rw [eq,Nat.pow_succ]; omega
    have a := fiber hb (band hb (k+1)).1 (short b k) (by rw [shortCard lo]; exact pos)
      (by simp [short,oddSum,odd]) (by rw [shortImage lo]; exact safe)
    have v : span (middle hb (k+1)) (short b k) = 8+k-1 := by
      simp only [short,spanCons,(band hb (k+1)).2.1]
      omega
    rw [v,shortImage lo,shortCard lo] at a
    exact a

def seven (b : Nat) := (p b 1).num b 0

theorem first (hb : 1 < b) (lo : 4 ≤ b) (eq : b = 2^(r+1)) :
    both hb 7 1 (b*(b-2)^2) (seven b) := by
  have path := (step (hb:=hb) (a_ok hb) (a_p (by omega)) 0).1
  have safe : Lychrel hb (seven b) := by
    unfold seven
    rw [← path]
    obtain ⟨pos,avoid⟩ := family (hb:=hb) eq 0
    exact ⟨by rw [iterate,iterate,add]; omega, fun i => by rw [← iterate_sum]; exact avoid _⟩
  have len := (actual hb (p_ok (by decide : 0 < 1) (by omega : 2*1 < b)) 0).2.2.2
  apply cover len safe
  · let m : Word b := [⟨b-2,by omega⟩]
    let qs := [1,0,2*b-2]
    have size : count b qs 1 = 1 := by
      have a : ways b 1 1 = 1 := by unfold ways ImagePairs.start; omega
      have z : ways b 0 0 = 1 := by unfold ways ImagePairs.start; omega
      have f : ways b 0 (2*b-2) = 1 := by unfold ways ImagePairs.start; omega
      simp only [qs,count,a,z,f]
    have v : image m qs = seven b := by
      simp [qs,m,image,span,layer,mirrorSum,value,fromLow,seven,p,Frame.num,Frame.calc,
            Frame.turn,Frame.run,PowerBases.read]
      sum_edge
    have a := fiber hb (m:=m) (by simp [m]) qs (by rw [size]; decide)
      (by simp [qs,oddSum]) (by rw [v]; exact safe)
    rw [v,size] at a
    exact a
  · let qs := [b+1,b-1,b-3]
    have size : count b qs 1 = b*(b-2)^2 := by
      simpa [short,constant,qs] using shortCard lo 0
    have v : image ([] : Word b) qs = seven b := by
      simp [qs,image,span,layer,mirrorSum,value,fromLow,seven,p,Frame.num,Frame.calc,
            Frame.turn,Frame.run,PowerBases.read]
      sum_edge
    have pos : 0 < b*(b-2)^2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have odd : (b+1)%2=1 := by rw [eq,Nat.pow_succ]; omega
    have a := fiber hb (m:=[]) (by simp) qs (by rw [size]; exact pos)
      (by simp [qs,oddSum,odd]) (by rw [v]; exact safe)
    rw [v,size] at a
    exact a

theorem every (hb : 1 < b) (lo : 4 ≤ b) (eq : b = 2^(r+1)) (D : Nat) (wide : 7 ≤ D) :
    ∃ y, both hb D (if D = 7 then 1 else 2) (b*(b-2)^2) y := by
  by_cases h : D = 7
  · subst D
    exact ⟨_,first hb lo eq⟩
  · rw [ite_eq_right h]
    have v := tall hb lo eq (D-8)
    rw [show 8+(D-8) = D by omega] at v
    exact ⟨_,v⟩

#print axioms every
#print axioms first
#print axioms tall

end TwoWidths
