import LanguageSlice

namespace DecimalLanguage
open Coded
open DecimalStrip (Gate Cell ten W O cut factor)
set_option maxHeartbeats 1600000
variable {d i j k m n x : Nat} {s t : Gate}

variable {target good : Flags} {out : Prop}

abbrev Mask := List Bool
abbrev Lang := Mask → Prop

def visit (x : Nat) : Bool := decide (O x 1=Ordinary.rev 10 (O x 1))
def record (x : Nat) : Nat → Mask
  | 0 => []
  | n+1 => visit x :: record (O x 1) n
def Actual (w : Mask) := ∃ x, 0<x ∧ record x w.length=w
def readMask (w : Mask) : Flags := fun i => w[i]?=some true

theorem record_length (x n : Nat) : (record x n).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [record,ih]

theorem combine (x m n : Nat) :
    record x (m+n)=record x m ++ record (O x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add,record,ih,record,List.cons_append,time,Nat.one_add]

theorem records (w : Mask) (p : 0<x) :
    record x w.length=w ↔ describes x w.length (readMask w) := by
  induction w generalizing x with
  | nil => simp [record,describes,p]
  | cons b w ih =>
    rw [List.length_cons,record,List.cons.injEq,ih (DecimalStrip.pos p 1)]
    have h : (visit x=b) ↔ (b=true ↔ O x 1=Ordinary.rev 10 (O x 1)) := by
      cases b <;> simp [visit]
    rw [h]
    constructor
    · rintro ⟨u,r⟩
      refine ⟨p,?_⟩
      intro i hi
      cases i with
      | zero => simpa [readMask] using u
      | succ i =>
        have a := r.2 i (by omega)
        simpa only [readMask,List.getElem?_cons_succ,time,Nat.one_add] using a
    intro r
    refine ⟨by simpa [readMask] using r.2 0 (by omega),DecimalStrip.pos p 1,?_⟩
    intro i hi
    simpa only [readMask,List.getElem?_cons_succ,time,Nat.one_add] using r.2 (i+1) (by omega)

theorem recognize (w : Mask) :
    Actual w ↔ ∃ d, (∀ i, d i=1 ∨ d i=10) ∧
      Path w.length (readMask w) d initial empty True := by
  rw [←exact_language]
  constructor
  · rintro ⟨x,h,r⟩
    exact ⟨x,(records w h).mp r⟩
  rintro ⟨x,r⟩
  exact ⟨x,r.1,(records w r.1).mpr r⟩

theorem parts {a b : Mask} (h : Actual (a++b)) : Actual a ∧ Actual b := by
  obtain ⟨x,p,e⟩ := h
  rw [List.length_append,combine] at e
  have u := congrArg (List.take a.length) e
  have t : record x a.length=a := by
    rwa [List.take_append_of_le_length (by simp [record_length]),
      List.take_of_length_le (by simp [record_length]),List.take_left] at u
  rw [t,List.append_cancel_left_eq] at e
  exact ⟨⟨x,p,t⟩,⟨O x a.length,DecimalStrip.pos p _,e⟩⟩

def Local (h : Nat) (w : Mask) :=
  ∀ a u b : Mask, a++u++b=w → u.length≤h → Actual u

theorem relax (h : Nat) {w : Mask} (p : Actual w) : Local h w := by
  rintro a u b rfl _
  exact (parts (parts p).1).2

theorem diagonal {w : Mask} (q : w.length≤n) : Local n w ↔ Actual w :=
  ⟨fun p => p [] w [] (by simp) q,relax _⟩

theorem local_parts {a b : Mask} (h : Local n (a++b)) : Local n a ∧ Local n b := by
  constructor
  · rintro p u r rfl e
    exact h p u (r++b) (by simp [List.append_assoc]) e
  rintro p u r rfl e
  exact h (a++p) u r (by simp [List.append_assoc]) e

end DecimalLanguage
