import AffineRows
import IntersectionDifference
import SetBase2
import SetBase4
import SetBase8

/-!
Intersection of two sets encoded by digits, uniformly in the exponent.
For b = 16a a digit ⟨u,v,w⟩ denotes u a + v t + w. Powers of two a
are handled by doubling t until 2t = a, then taking six fixed steps.
-/
namespace SetPowers
open Coded Intersection AffineRows

def bits (a b c d : Ends) (i : Bit) :=
  if i.1 then (if i.2 then d else c) else (if i.2 then b else a)
def pick (a b c : Ends) := bits a b b c

def input : Frame :=
  ⟨⟨[6, base-11, base-6, 13, 2],
     [0, 0, 0, 0, 0]⟩,
   bits ⟨[base-11, base-7, 6, 2, base-11, base-6, 13, 2],
     [0, 0, 0, 0, 0, 6, 0, 2]⟩
        ⟨[base-11, base-7, 6, 2, base-11, base-6, 13, 2],
     [0, 0, 0, 0, 2, 0, 6, 0]⟩
        ⟨[base-13, base-1, 0, 4, base-11, base-6, 13, 2],
     [0, 0, 0, 0, 0, 6, 0, 2]⟩
        ⟨[base-13, base-1, 0, 4, base-11, base-6, 13, 2],
     [0, 0, 0, 0, 2, 0, 6, 0]⟩,
   [base-11, base-2, 1, 10, base-7, base-1, 0, 0, 0, 0, 0, 0]⟩

def test : Frame :=
  ⟨⟨[6, base-11, base-6, 13, 2],
     [2, 13, base-6, base-11, 6]⟩,
   pick ⟨[base-9, base-7, 12, 2, base-11, base-6, 13, 2],
     [2, 13, base-6, base-11, 2, 12, base-7, base-9]⟩
        ⟨[base-11, base-1, 6, 4, base-11, base-6, 13, 2],
     [2, 13, base-6, base-11, 4, 6, base-1, base-11]⟩
        ⟨[base-12, 5, 0, 6, base-11, base-6, 13, 2],
     [2, 13, base-6, base-11, 6, 1, 5, base-13]⟩,
   [base-11, base-2, 1, 10, base-7, base-1, base-1, base-7, 10, 1, base-2, base-11]⟩

def run : Frame :=
  ⟨⟨[⟨0,13,0⟩, ⟨16,-21,0⟩, ⟨16,-11,-1⟩, ⟨0,27,-1⟩, ⟨0,5,0⟩],
     [⟨0,5,-1⟩, ⟨0,27,0⟩, ⟨16,-11,0⟩, ⟨16,-21,-1⟩, ⟨0,13,-1⟩]⟩,
   pick ⟨[⟨16,-17,0⟩, ⟨16,-13,-1⟩, ⟨0,25,-1⟩, ⟨0,5,0⟩, ⟨16,-21,0⟩, ⟨16,-11,-1⟩, ⟨0,27,-1⟩, ⟨0,5,0⟩],
     [⟨0,5,-1⟩, ⟨0,27,0⟩, ⟨16,-11,0⟩, ⟨16,-21,-1⟩, ⟨0,5,-1⟩, ⟨0,25,0⟩, ⟨16,-13,0⟩, ⟨16,-17,-1⟩]⟩
        ⟨[⟨16,-21,0⟩, ⟨16,-1,-1⟩, ⟨0,13,-1⟩, ⟨0,9,0⟩, ⟨16,-21,0⟩, ⟨16,-11,-1⟩, ⟨0,27,-1⟩, ⟨0,5,0⟩],
     [⟨0,5,-1⟩, ⟨0,27,0⟩, ⟨16,-11,0⟩, ⟨16,-21,-1⟩, ⟨0,9,-1⟩, ⟨0,13,0⟩, ⟨16,-1,0⟩, ⟨16,-21,-1⟩]⟩
        ⟨[⟨16,-25,0⟩, ⟨0,11,-1⟩, ⟨0,1,0⟩, ⟨0,13,0⟩, ⟨16,-21,0⟩, ⟨16,-11,-1⟩, ⟨0,27,-1⟩, ⟨0,5,0⟩],
     [⟨0,5,-1⟩, ⟨0,27,0⟩, ⟨16,-11,0⟩, ⟨16,-21,-1⟩, ⟨0,13,-1⟩, ⟨0,1,0⟩, ⟨0,11,0⟩, ⟨16,-25,0⟩]⟩,
   [⟨16,-21,0⟩, ⟨16,-3,-1⟩, ⟨0,3,-1⟩, ⟨0,21,0⟩, ⟨16,-13,0⟩, base-1, base-1, ⟨16,-13,-1⟩, ⟨0,21,-1⟩, ⟨0,3,0⟩, ⟨16,-3,0⟩, ⟨16,-21,-1⟩]⟩

def e0 : Frame :=
  ⟨⟨[⟨13,0,-1⟩, ⟨11,0,0⟩, ⟨5,0,0⟩, ⟨11,0,-1⟩, ⟨5,0,-1⟩],
     [⟨5,0,0⟩, ⟨11,0,0⟩, ⟨5,0,-1⟩, ⟨11,0,-1⟩, ⟨13,0,-1⟩]⟩,
   pick ⟨[⟨15,0,0⟩, ⟨3,0,0⟩, ⟨9,0,-1⟩, ⟨5,0,-1⟩, ⟨11,0,0⟩, ⟨5,0,0⟩, ⟨11,0,-1⟩, ⟨5,0,-1⟩],
     [⟨5,0,0⟩, ⟨11,0,0⟩, ⟨5,0,-1⟩, ⟨11,0,-1⟩, ⟨5,0,0⟩, ⟨9,0,0⟩, ⟨3,0,-1⟩, ⟨15,0,-1⟩]⟩
        ⟨[⟨11,0,0⟩, ⟨15,0,-1⟩, ⟨13,0,-1⟩, ⟨9,0,-1⟩, ⟨11,0,0⟩, ⟨5,0,0⟩, ⟨11,0,-1⟩, ⟨5,0,-1⟩],
     [⟨5,0,0⟩, ⟨11,0,0⟩, ⟨5,0,-1⟩, ⟨11,0,-1⟩, ⟨9,0,-1⟩, ⟨13,0,0⟩, ⟨15,0,-1⟩, ⟨11,0,-1⟩]⟩
        ⟨[⟨7,0,0⟩, ⟨11,0,-1⟩, ⟨1,0,0⟩, ⟨13,0,-1⟩, ⟨11,0,0⟩, ⟨5,0,0⟩, ⟨11,0,-1⟩, ⟨5,0,-1⟩],
     [⟨5,0,0⟩, ⟨11,0,0⟩, ⟨5,0,-1⟩, ⟨11,0,-1⟩, ⟨13,0,-1⟩, ⟨1,0,0⟩, ⟨11,0,-1⟩, ⟨7,0,0⟩]⟩,
   [⟨11,0,0⟩, ⟨13,0,-1⟩, ⟨3,0,0⟩, ⟨5,0,0⟩, ⟨3,0,0⟩, base-1, base-1, ⟨3,0,0⟩, ⟨5,0,-1⟩, ⟨3,0,0⟩, ⟨13,0,-1⟩, ⟨11,0,-1⟩]⟩

def e1 : Frame :=
  ⟨⟨[1, ⟨10,0,-1⟩, ⟨6,0,-1⟩, ⟨10,0,0⟩, ⟨6,0,-1⟩],
     [⟨10,0,0⟩, ⟨6,0,-1⟩, ⟨10,0,0⟩, ⟨6,0,0⟩, ⟨10,0,-2⟩]⟩,
   pick ⟨[⟨10,0,0⟩, ⟨14,0,-1⟩, ⟨6,0,0⟩, ⟨2,0,-1⟩, ⟨10,0,0⟩, ⟨6,0,-1⟩, ⟨10,0,0⟩, ⟨6,0,-1⟩],
     [⟨10,0,0⟩, ⟨6,0,-1⟩, ⟨10,0,0⟩, ⟨6,0,-1⟩, ⟨10,0,0⟩, ⟨2,0,-1⟩, ⟨6,0,0⟩, ⟨14,0,-1⟩]⟩
        ⟨[⟨10,0,0⟩, ⟨6,0,0⟩, ⟨14,0,-1⟩, ⟨10,0,0⟩, ⟨2,0,-1⟩, ⟨6,0,-1⟩, ⟨10,0,0⟩, ⟨6,0,-1⟩],
     [⟨10,0,0⟩, ⟨6,0,-1⟩, ⟨10,0,0⟩, ⟨6,0,0⟩, ⟨2,0,-1⟩, ⟨10,0,0⟩, ⟨14,0,-1⟩, ⟨6,0,-1⟩]⟩
        ⟨[⟨10,0,-1⟩, ⟨14,0,1⟩, ⟨6,0,-2⟩, ⟨2,0,1⟩, ⟨10,0,-1⟩, ⟨6,0,-1⟩, ⟨10,0,0⟩, ⟨6,0,-1⟩],
     [⟨10,0,0⟩, ⟨6,0,-1⟩, ⟨10,0,0⟩, ⟨6,0,0⟩, ⟨10,0,-2⟩, ⟨2,0,1⟩, ⟨6,0,-2⟩, ⟨14,0,0⟩]⟩,
   [⟨10,0,0⟩, ⟨6,0,0⟩, ⟨10,0,-2⟩, ⟨6,0,0⟩, ⟨10,0,-1⟩, ⟨6,0,1⟩, base-1, base-2, ⟨6,0,0⟩, ⟨10,0,-1⟩, ⟨6,0,1⟩, ⟨10,0,-1⟩, ⟨6,0,-1⟩]⟩

def e2 : Frame :=
  ⟨⟨[⟨10,0,0⟩, 0, 0, 0, 0],
     [base-1, base-1, base-1, base-1, ⟨10,0,-1⟩]⟩,
   pick ⟨[⟨8,0,0⟩, ⟨4,0,-1⟩, ⟨8,0,-1⟩, ⟨12,0,0⟩, 0, 0, 0, 0],
     [base-1, base-1, base-1, base-1, ⟨12,0,-1⟩, ⟨8,0,0⟩, ⟨4,0,0⟩, ⟨8,0,-1⟩]⟩
        ⟨[0, ⟨4,0,0⟩, ⟨8,0,-1⟩, ⟨12,0,-1⟩, ⟨8,0,0⟩, 0, 0, 0],
     [base-1, base-1, base-1, ⟨8,0,-1⟩, ⟨12,0,0⟩, ⟨8,0,0⟩, ⟨4,0,-1⟩, base-1]⟩
        ⟨[⟨8,0,0⟩, ⟨4,0,-1⟩, ⟨8,0,-1⟩, ⟨12,0,0⟩, 0, 0, 0, 0],
     [base-1, base-1, base-1, base-1, ⟨12,0,-1⟩, ⟨8,0,0⟩, ⟨4,0,0⟩, ⟨8,0,-1⟩]⟩,
   [0, 0, 0, 0, 0, ⟨6,0,0⟩, base-1, ⟨6,0,-1⟩, base-1, base-1, base-1, base-1, base-1]⟩

def e3 : Frame :=
  ⟨⟨[1, ⟨4,0,-1⟩, base-1, base-1, base-1],
     [0, 0, 0, 0, ⟨4,0,-1⟩]⟩,
   fun _ => ⟨[base-1, base-1, ⟨8,0,0⟩, 0, ⟨8,0,-1⟩, base-1, base-1, base-1],
     [0, 0, 0, 0, ⟨8,0,-1⟩, base-1, ⟨8,0,0⟩, 0]⟩,
   [base-1, base-1, base-1, base-1, base-1, base-1, ⟨12,0,0⟩, base-2, ⟨12,0,0⟩, 0, 0, 0, 0, 0]⟩

def e4 : Frame :=
  ⟨⟨[⟨4,0,0⟩, ⟨4,0,0⟩, 0, 0, 0],
     [base-1, base-1, base-1, ⟨4,0,-1⟩, ⟨4,0,0⟩]⟩,
   fun _ => ⟨[0, ⟨8,0,0⟩, ⟨8,0,-1⟩, ⟨8,0,-1⟩, ⟨8,0,0⟩, 0, 0, 0],
     [base-1, base-1, base-1, ⟨8,0,-1⟩, ⟨8,0,0⟩, ⟨8,0,0⟩, ⟨8,0,-1⟩, base-1]⟩,
   [0, 0, 0, 0, 0, ⟨12,0,0⟩, ⟨12,0,-1⟩, ⟨12,0,-1⟩, ⟨12,0,-1⟩, base-1, base-1, base-1, base-1, base-1]⟩

def e5 : Frame :=
  ⟨⟨[⟨8,0,0⟩, ⟨8,0,0⟩, 0, 0, 0],
     [base-1, base-1, base-1, ⟨8,0,-1⟩, ⟨8,0,0⟩]⟩,
   fun _ => ⟨[0, 0, 0, 0, 0, 0, 0, 0],
     [base-1, base-1, base-1, base-1, base-1, base-1, base-1, base-1]⟩,
   [0, 0, 0, 0, 0, ⟨8,0,0⟩, ⟨8,0,-1⟩, ⟨8,0,-1⟩, ⟨8,0,-1⟩, base-1, base-1, base-1, base-1, base-1]⟩

def e6 : Frame :=
  ⟨⟨[1, 0, base-1, base-1, base-1],
     [0, 0, 0, 0, 0]⟩,
   fun _ => ⟨[base-1, base-1, base-1, base-1, base-1, base-1, base-1, base-1],
     [0, 0, 0, 0, 0, 0, 0, 0]⟩,
   [base-1, base-1, base-1, base-1, base-1, base-1, base-1, base-2, base-1, 0, 0, 0, 0, 0, 0]⟩

def full : Range := ⟨1,false⟩
def quiet : Carry := ⟨false,0,0,0⟩
def next : Carry := ⟨false,0,0,1⟩
def grow : Carry := ⟨true,base-1,1,0⟩
def firstGrowth : Carry := ⟨true,⟨10,0,-1⟩,0,0⟩

private theorem start : transition full quiet input test := by decide +kernel
private theorem enterRun : transition ⟨2,false⟩ next test (run.sub 0 1) := by decide +kernel
private theorem loopStep : transition ⟨4,false⟩ next run (run.sub 2 0) := by decide +kernel
private theorem exitRun : transition ⟨2,true⟩ quiet run e0 := by decide +kernel
private theorem advance0 : transition full firstGrowth e0 e1 := by decide +kernel
private theorem advance1 : transition full next e1 e2 := by decide +kernel
private theorem advance2 : transition full grow e2 e3 := by decide +kernel
private theorem advance3 : transition full next e3 e4 := by decide +kernel
private theorem advance4 : transition full next e4 e5 := by decide +kernel
private theorem advance5 : transition full grow e5 e6 := by decide +kernel

private theorem asym0 : e0.ends.mismatch full := by decide +kernel
private theorem asym1 : e1.ends.mismatch full := by decide +kernel
private theorem asym2 : e2.ends.mismatch full := by decide +kernel
private theorem asym3 : e3.ends.mismatch full := by decide +kernel
private theorem asym4 : e4.ends.mismatch full := by decide +kernel
private theorem asym5 : e5.ends.mismatch full := by decide +kernel
private theorem asymR : run.ends.mismatch ⟨2,false⟩ := by decide +kernel
private theorem asymI : input.ends.mismatch full := by decide +kernel

variable {a t : Nat} (ha : 1 < 16*a)

private theorem detects : Detector (test.row ha 1) := by
  have h : Inside full a 1 := ⟨by decide,by change 1*1 ≤ a; omega,by intro h; contradiction⟩
  have bad := Ends.different ha (x:=test.tile (true,true)) (by decide +kernel) h
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨x,y⟩
  cases x <;> cases y
  · exact iff_of_true rfl (by decide)
  · exact iff_of_true rfl (by decide)
  · exact iff_of_true rfl (by decide)
  · exact iff_of_false bad (fun he => he rfl)

theorem independent : Independent (input.row ha 1) 5 17 8 := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨x,y⟩
  cases x <;> cases y <;> exact ⟨rfl,rfl,rfl,rfl⟩

private theorem arrived : e6.row ha t = target ha 3 6 8 := by
  have z : dig ha t 0 = PowerBases.digit ha false := by
    apply Fin.ext
    simp [dig,PowerBases.digit]
  have f : dig ha t (base-1) = PowerBases.digit ha true := by
    apply Fin.ext
    have h := Nat.mod_eq_of_lt (show 16*a-1 < 16*a by omega)
    simp only [dig,eval_sub,eval_base,eval_one,PowerBases.digit,ite_true]
    rw [show (↑(16*a : Nat)-(1:Int)).toNat = 16*a-1 by omega,h]
  have init : AffineRows.read ha t [1,0] = PowerBases.asWord ha [1,0] := by
    simp [AffineRows.read,dig,PowerBases.asWord]
  have mid : AffineRows.read ha t [base-1,base-2,base-1] =
      PowerBases.asWord ha [16*a-1,16*a-2,16*a-1] := by
    have two : (2:L).eval a t = 2 := by change L.eval ⟨0,0,2⟩ _ _ = _; simp [L.eval]
    simp only [AffineRows.read,dig,PowerBases.asWord,List.map_cons,List.map_nil,eval_sub,eval_base,
               eval_one,two]
    simp only [show (↑(16*a : Nat)-(1:Int)).toNat = 16*a-1 by omega,
        show (↑(16*a : Nat)-(2:Int)).toNat = 16*a-2 by omega]
  have end0 : AffineRows.read ha t [0,0] = PowerBases.asWord ha [0,0] := by
    simp [AffineRows.read,dig,PowerBases.asWord]
  unfold target
  simp only [PowerBases.a,← init,← mid,← end0]
  simp only [e6,Frame.row,Ends.toPair,AffineRows.read,List.map_cons,List.map_nil,z,f]
  rfl

/-- A suffix of the route consists of links followed by one last step.
The initial row is tested separately. -/
def Route (r : Row (16*a)) (n : Nat) : Prop :=
  ∃ (path : Links (16*a)) (last : Coeff),
    path.length = n ∧ Chain (target ha 3 6 8) r path last

variable {ha} in
private theorem prepend {x y : Row (16*a)} {n : Nat} {m : Coeff}
    (move : Edge m x y) (ne : Asym y) (tail : Route ha y n) : Route ha x (n+1) := by
  obtain ⟨path,last,len,good⟩ := tail
  exact ⟨(m,y)::path,last,by rw [List.length_cons,len],move,ne,good⟩

private theorem finish (h : Inside full a t) : Route ha (e0.row ha t) 5 := by
  refine prepend (edge ha h advance0) (Ends.different ha asym1 h) ?_
  refine prepend (edge ha h advance1) (Ends.different ha asym2 h) ?_
  refine prepend (edge ha h advance2) (Ends.different ha asym3 h) ?_
  refine prepend (edge ha h advance3) (Ends.different ha asym4 h) ?_
  refine prepend (edge ha h advance4) (Ends.different ha asym5 h) ?_
  have e := edge ha h advance5
  rw [arrived] at e
  exact ⟨[],_,rfl,e⟩

private theorem inRange (ht : 1 ≤ t) (le : t ≤ a) : Inside full a t :=
  ⟨ht,by change 1*t ≤ a; omega,by intro h; contradiction⟩

private theorem inRun (ht : 1 ≤ t) (le : 2*t ≤ a) : Inside ⟨2,false⟩ a t :=
  ⟨ht,le,by intro h; contradiction⟩

private theorem loop (j : Nat) (ht : 1 ≤ t) (eq : a = t * 2^(j+1)) :
    Route ha (run.row ha t) (6+j) := by
  induction j generalizing t with
  | zero =>
    have e : a = 2*t := by simp at eq; omega
    have h : Inside ⟨2,true⟩ a t := ⟨ht,Nat.le_of_eq e.symm,fun _ => e⟩
    have ok := inRange ht (show t ≤ a by omega)
    exact prepend (edge ha h exitRun) (Ends.different ha asym0 ok) (finish ha ok)
  | succ j ih =>
    have eq' : a = 2*t * 2^(j+1) := by rw [eq,Nat.pow_succ _ (j+1)]; grind
    have low : 2 ≤ 2^(j+1) := by
      have := Nat.two_pow_pos j
      rw [Nat.pow_succ]
      omega
    have le : 4*t ≤ a := by
      have := Nat.mul_le_mul_left (2*t) low
      omega
    have h : Inside ⟨4,false⟩ a t := ⟨ht,le,by intro h; contradiction⟩
    have stepT := edge ha h loopStep
    rw [Frame.sub_row,Nat.add_zero] at stepT
    have ok := inRun (t:=2*t) (a:=a) (by omega) (by omega)
    exact prepend stepT (Ends.different ha asymR ok) (ih (by omega) eq')

private theorem route (j : Nat) (eq : a = 2^j) :
    Route ha (test.row ha 1) (6+j) := by
  cases j with
  | zero =>
    have one : a = 1 := by simpa using eq
    subst a
    have step0 : Edge (quiet.coeff 1 1) (test.row ha 1) (e0.row ha 1) := by
      change Edge (quiet.coeff 1 1) (test.row (a:=1) (by decide) 1) (e0.row (a:=1) (by decide) 1)
      decide +kernel
    have h := inRange (t:=1) (a:=1) (by decide) (by decide)
    exact prepend step0 (Ends.different ha asym0 h) (finish ha h)
  | succ j =>
    have h := inRun (a:=a) (t:=1) (by decide) (by
      have := Nat.two_pow_pos j
      rw [eq,Nat.pow_succ]
      omega)
    have stepT := edge ha h enterRun
    rw [Frame.sub_row] at stepT
    exact prepend stepT (Ends.different ha asymR h) (loop ha j (t:=1) (by decide) (by simpa))

theorem plan (j : Nat) (eq : a = 2^j) :
    ∃ p : Plan (16*a), Sound ha p ∧ p.input = input.row ha 1 ∧
      p.tail.length = 6+j ∧ p.u = 3 ∧ p.v = 6 ∧ p.h = 8 ∧ p.first = test.row ha 1 := by
  obtain ⟨path,last,len,chain⟩ := route ha j eq
  have h := inRange (a:=a) (t:=1) (by decide) (by omega)
  refine ⟨⟨input.row ha 1,test.row ha 1,quiet.coeff a 1,path,last,3,6,8⟩,
       ⟨edge ha h start,Ends.different ha asymI h,detects ha,chain⟩,rfl,len,rfl,rfl,rfl,rfl⟩

private theorem power {j : Nat} (eq : a = 2^j) : 16*a = 2^(j+4) := by
  rw [eq,Nat.pow_add,Nat.mul_comm]

/-- The input length is 22 + 16m. Every pair reaches exactly the same
number at time j+8. Palindromes are impossible from time two onward. -/
theorem trajectory (j : Nat) (eq : a = 2^j) (w : Bits) :
    let n := (input.row ha 1).num w
    iterate ha n (j+8) = (PowerBases.a (16*a)).num (16*a) (9+8*w.length) ∧
    Lychrel ha (iterate ha n 2) ∧
    (Lychrel ha n ↔ (true,true) ∈ w) ∧
    (VanLandingham.Lychrel (16*a) n ↔ (true,true) ∈ w) := by
  obtain ⟨p,good,initial,len,u,v,h,_⟩ := plan ha j eq
  dsimp only
  rw [← initial]
  have e := arrival ha good w
  rw [len,u,v,h,show 6+j+2 = j+8 by omega,show 3+(8*w.length+6) = 9+8*w.length by omega] at e
  exact ⟨e,after_two ha (power eq) good w,reduction ha (power eq) good w⟩

theorem cut (j : Nat) (eq : a = 2^j) : Restriction ha 11 11 8 := by
  obtain ⟨p,good,initial,_⟩ := plan ha j eq
  exact restrict (left:=5) (right:=17) (h:=8) ha (power eq) good
    (by rw [initial]; exact independent ha) 6 (by rw [initial]; exact Nat.le_add_right 6 6)

theorem large {b j : Nat} (hb : 1 < b) (eq : b = 2^(j+4)) : Restriction hb 11 11 8 := by
  have e : b = 16*2^j := eq.trans (power (a:=2^j) rfl).symm
  clear eq
  subst b
  exact cut hb j rfl

theorem difference {b j : Nat} (hb : 1 < b) (eq : b = 2^(j+4)) : Diagonal hb 11 11 8 := by
  have e : b = 16*2^j := eq.trans (power (a:=2^j) rfl).symm
  clear eq
  subst b
  obtain ⟨p,good,initial,_,_,_,_,first⟩ := plan hb j rfl
  exact diagonal (left:=5) (right:=17) (h:=8) hb (power (a:=2^j) rfl) good
    (by rw [initial]; exact independent hb) 6
    (by rw [first]; exact Nat.le_add_right 6 6) (by rw [initial,first]; rfl)

/-- One theorem for every positive power of two, for both starting rules. -/
theorem languages {b j : Nat} (hb : 1 < b) (eq : b = 2^(j+1)) :
    ¬Regular b (Lychrel hb) ∧ ¬Regular b (VanLandingham.Lychrel b) := by
  match j with
  | 0 => subst b; exact SetBase2.languages
  | 1 => subst b; exact SetBase4.languages
  | 2 => subst b; exact SetBase8.languages
  | k+3 => exact nonregular (large (j:=k) hb eq)

#print axioms SetPowers.plan
#print axioms SetPowers.trajectory
#print axioms SetPowers.cut
#print axioms SetPowers.large
#print axioms SetPowers.difference
#print axioms SetPowers.languages
end SetPowers
