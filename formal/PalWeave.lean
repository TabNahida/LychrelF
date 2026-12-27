import CutImages
import PositiveSteps

/-! Binary palindromes entering the moving-cut family in three additions.
The parameter list alternates run lengths minus two with gap lengths minus
two. Multiplication by three lengthens the packets and shortens the gaps. -/
namespace TriplePal
open Coded PowerBases Ordinary PowerCuts PowerCuts.Strip RadixShift
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem two : 1 < 2 := by decide

def packet (a : Nat) := [1,0] ++ RadixShift.run 2 (a+2) ++ [0,1]
def triple (a : Nat) := [1,0,0,0] ++ RadixShift.run 2 a ++ [0,1,1,1]
def space (a : Nat) := blank (a+2)

def weave (f g : Nat → List Nat) : List Nat → List Nat
  | [] => []
  | a::l => f a ++ weave g f l

def word := weave packet space
def out := weave triple blank

def odd (l : List Nat) := l.length%2=1

variable {x y : List Nat}

theorem switch (f g : Nat → List Nat) (l : List Nat) (a : Nat) :
    weave f g (l++[a]) = weave f g l ++ (if l.length%2=1 then g a else f a) := by
  induction l generalizing f g with
  | nil => simp [weave]
  | cons i l ih =>
    by_cases s : l.length%2=1
    · have c : (l.length+1)%2≠1 := by omega
      simp [weave,ih,c,s]
    · have c : (l.length+1)%2=1 := by omega
      simp [weave,ih,c,s]

theorem turn (f g : Nat → List Nat) (l : List Nat) :
    (weave f g l).reverse =
      if l.length%2=1 then weave (fun a => (f a).reverse) (fun a => (g a).reverse) l.reverse
      else weave (fun a => (g a).reverse) (fun a => (f a).reverse) l.reverse := by
  induction l generalizing f g with
  | nil => simp [weave]
  | cons a l ih =>
    by_cases s : l.length%2=1
    · have c : (l.length+1)%2≠1 := by omega
      simp [weave,ih,c,s,switch]
    · have c : (l.length+1)%2=1 := by omega
      simp [weave,ih,c,s,switch]

theorem reverseWord (h : odd x) : (word x).reverse = word x.reverse := by
  have a : (fun i => (packet i).reverse) = packet := by
    funext i
    simp [packet,symmRun]
  have b : (fun i => (space i).reverse) = space := by
    funext i
    simp [space,blank]
  unfold odd at h
  unfold word
  rw [turn,a,b]
  simp [h]

theorem lenP (a : Nat) : (packet a).length = a+6 := by
  simp [packet,size]

theorem lenT (a : Nat) : (triple a).length = a+8 := by
  simp [triple,size]

theorem wordOK (x : List Nat) : allowed 2 (word x) ∧ allowed 2 (weave space packet x) := by
  induction x with
  | nil => simp [word,weave,allowed]
  | cons a x ih =>
    rw [word,weave,weave,joint,joint]
    have p : allowed 2 (packet a) := by
      rw [packet,joint,joint]
      exact ⟨⟨by simp [allowed],validRun two _⟩,by simp [allowed]⟩
    exact ⟨⟨p,ih.2⟩,validBlank two _,ih.1⟩

theorem outOK (x : List Nat) : allowed 2 (out x) ∧ allowed 2 (weave blank triple x) := by
  induction x with
  | nil => simp [out,weave,allowed]
  | cons a x ih =>
    rw [out,weave,weave,joint,joint]
    have p : allowed 2 (triple a) := by
      rw [triple,joint,joint]
      exact ⟨⟨by simp [allowed],validRun two _⟩,by simp [allowed]⟩
    exact ⟨⟨p,ih.2⟩,validBlank two _,ih.1⟩

theorem starts (h : odd x) :
    0 < (word x).head?.getD 0 ∧ 0 < (out x).head?.getD 0 := by
  cases x with
  | nil => simp [odd] at h
  | cons a l => simp [word,out,weave,packet,triple]

theorem packetRun (a : Nat) (l : List Nat) :
    streak 1 ((packet a ++ l).drop 2) = a+2 := by
  rw [packet,List.append_assoc,List.append_assoc]
  change streak 1 (List.replicate (a+2) 1 ++ ([0,1] ++ l)) = a+2
  rw [countStreak]
  simp [streak]

theorem spaceRun (a : Nat) (l : List Nat) :
    streak 0 (space a ++ weave packet space l) = a+2 := by
  rw [space,blank,countStreak]
  cases l <;> simp [weave,streak,packet]

theorem injectBoth (x y : List Nat) :
    (weave packet space x = weave packet space y → x=y) ∧
    (weave space packet x = weave space packet y → x=y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp
    | cons j y =>
      have a : (packet j).length ≠ 0 := by rw [lenP]; omega
      have c : (space j).length ≠ 0 := by simp [space]
      constructor <;> intro e <;> have z := congrArg List.length e <;>
        simp only [weave,List.length_append,List.length_nil] at z <;> omega
  | cons i x ih =>
    cases y with
    | nil =>
      constructor <;> intro e <;> have z := congrArg List.length e <;>
        simp [weave,lenP,space] at z
    | cons j y =>
      rw [weave,weave,weave,weave]
      constructor
      · intro e
        have z := packetRun i (weave space packet x)
        rw [e,packetRun] at z
        obtain rfl : i=j := by omega
        rw [(ih y).2 (List.append_cancel_left e)]
      · intro e
        have z := spaceRun i x
        rw [e,spaceRun] at z
        obtain rfl : i=j := by omega
        rw [(ih y).1 (List.append_cancel_left e)]

def strip : List Nat → Strip
  | [] => tip 1
  | a::l => Strip.add 1 a (strip l)

theorem flipStrip (x : List Nat) : (strip x).flip = strip x.reverse := by
  have a (y : List Nat) (i : Nat) : strip (y++[i]) = (strip y).put i 1 := by
    induction y <;> simp_all [strip,put]
  induction x <;> simp_all [strip,Strip.flip]

theorem valid (h : odd x) (m : x.reverse=x) : (strip x).Valid := by
  have e (l : List Nat) : (strip l).even = true ↔ odd l := by
    induction l with
    | nil => simp [strip,even,odd]
    | cons a l ih =>
      cases z : (strip l).even <;> simp [strip,even,odd,z] at ih ⊢ <;> omega
  have g (p : Nat) (l : List Nat) : (strip l).good p 1 := by
    induction l generalizing p with
    | nil => simp [strip,good]
    | cons a l ih => exact ⟨by omega,ih a⟩
  exact ⟨by rw [flipStrip,m],(e _).mpr h,g _ _⟩

@[elab_as_elim] theorem pairInd {motive : List Nat → Prop}
    (nil : motive []) (singleton : ∀ a, motive [a])
    (cons : ∀ i j l, motive l → motive (i::j::l)) (x : List Nat) : motive x := by
  match x with
  | [] => exact nil
  | [a] => exact singleton a
  | i::j::l => exact cons i j l (pairInd nil singleton cons l)

theorem shiftWord (h : odd x) : (strip x).start 2 = word x ++ blank 3 := by
  induction x using pairInd with
  | nil => simp [odd] at h
  | singleton a =>
    rw [strip,strip,start,start,word,weave,weave,List.append_nil,
      chunk,chunk,barCat,barRun,packet,Nat.add_comm 1 a,Nat.add_assoc,List.append_assoc]
    simp [List.append_assoc,bar]
  | cons a j l ih =>
    have o : odd l := by unfold odd at *; simp at h; omega
    rw [strip,strip,start,start,barCat,twice (startOK two _),ih o,
        chunk,chunk,barCat,barRun,word,weave,weave,packet,space,
        Nat.add_comm 1 a,Nat.add_comm 1 j]
    simp [bar,List.append_assoc]

end TriplePal
