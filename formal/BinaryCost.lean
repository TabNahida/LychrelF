import BinaryCapacity

/-!
A 15-state lower bound on the binary digit pairs with no choice of
splitting. The finite table only needs to satisfy inequalities. In
particular its generation algorithm is outside the trusted proof.
-/
namespace BinaryPeak
open Coded Ordinary ImagePairs BinaryOverlap TwoWidths
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

/-- The shorter word has n positions left.  Corrections at the
high and low ends are stored with biases 3 and 1. -/
abbrev bal (n p c x y : Nat) := x + p*2^n + c = y + 3*2^n + 1

theorem inward {n p c x y q r : Nat}
    (lo : c ≤ 2) (a : q ≤ 2) (b : r ≤ 2)
    (dx : x+2 ≤ 2*2^(n+1)) (dy : y+2 ≤ 2*2^n)
    (eq : bal (n+2) p c (layer 2 (n+1) q x) (layer 2 n r y)) :
    ∃ P C : Nat, P ≤ 4 ∧ C ≤ 2 ∧ 2*(q+p) = P+r+3 ∧ q+c+1 = r+2*C ∧ bal n P C x y := by
  let C := (q+c+1-r)/2
  unfold bal layer at eq
  rw [Nat.pow_add 2 n 2,Nat.pow_succ,← Nat.mul_assoc q,← Nat.mul_assoc p,
      ← Nat.mul_assoc 3] at eq
  rw [Nat.pow_succ] at dx
  have h : q+c+1 = r+2*C := by unfold C; omega
  have k : C ≤ 2 := by omega
  have L : r+3 ≤ 2*(q+p) := by
    by_cases f : 2*(q+p) ≤ r+2
    · have t := Nat.mul_le_mul_right (2^n) f
      rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul] at t
      omega
    · omega
  have U : 2*(q+p) ≤ r+7 := by
    by_cases f : r+8 ≤ 2*(q+p)
    · have t := Nat.mul_le_mul_right (2^n) f
      rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul] at t
      omega
    · omega
  let P := 2*(q+p)-(r+3)
  have e : 2*(q+p) = P+r+3 := by omega
  refine ⟨P,C,by omega,k,e,h,?_⟩
  have t := congrArg (fun u => u*2^n) e
  simp only [Nat.mul_assoc,Nat.add_mul] at t
  unfold bal
  omega

def cap : Nat → List Nat
  | 0 => [8,8,0,8,0,8,0,8,0,8,0,8,0,8,8]
  | 1 => [8,1,8,8,1,0,0,8,0,0,1,8,8,1,8]
  | 2 => [8,8,1,1,2,1,1,2,1,1,2,1,1,8,8]
  | 3 => [2,2,8,2,1,1,2,3,2,1,1,2,8,2,2]
  | 4 => [8,3,2,3,3,2,2,2,2,2,3,3,2,3,8]
  | 5 => [3,3,8,2,2,2,2,3,2,2,2,2,8,3,3]
  | 6 => [4,4,3,3,3,3,4,2,4,3,3,3,3,4,4]
  | 7 => [4,4,8,3,3,3,3,3,3,3,3,3,8,4,4]
  | 8 => [5,5,4,3,4,4,4,2,4,4,4,3,4,5,5]
  | 9 => [5,5,8,4,4,4,4,3,4,4,4,4,8,5,5]
  | 10 => [6,6,5,3,5,5,4,2,4,5,5,3,5,6,6]
  | 11 => [6,6,8,4,5,5,5,3,5,5,5,4,8,6,6]
  | 12 => [7,7,6,3,5,5,4,2,4,5,5,3,6,7,7]
  | 13 => [7,7,8,4,6,6,5,3,5,6,6,4,8,7,7]
  | 14 => [8,7,7,3,5,5,4,2,4,5,5,3,7,7,8]
  | 15 => [8,8,8,4,6,6,5,3,5,6,6,4,8,8,8]
  | _ => []

def level (n : Nat) := if n < 14 then n else 14+n%2
def score (n p c : Nat) := ((cap (level n))[3*p+c]?).getD 0

def validEdge (n p c q r : Nat) :=
  let P := 2*(q+p)-(r+3)
  let C := (q+c+1-r)/2
  decide ((P ≤ 4 ∧ C ≤ 2 ∧ 2*(q+p) = P+r+3 ∧ q+c+1 = r+2*C) →
    score (n+2) p c ≤ dropBit 0 q + dropBit 0 r + score n P C)

theorem edges :
    (List.range 16).all (fun n => (List.range 5).all (fun p =>
      (List.range 3).all (fun c => (List.range 3).all (fun q =>
        (List.range 3).all (validEdge n p c q))))) = true := by decide +kernel

theorem advance {p c q r P C : Nat} (n : Nat)
    (hp : p ≤ 4) (hc : c ≤ 2) (hq : q ≤ 2) (hr : r ≤ 2)
    (hP : P ≤ 4) (hC : C ≤ 2) (u : 2*(q+p) = P+r+3) (v : q+c+1 = r+2*C) :
    score (n+2) p c ≤ dropBit 0 q + dropBit 0 r + score n P C := by
  have less : level n < 16 := by unfold level; split <;> omega
  have g := List.all_eq_true.mp edges (level n) (List.mem_range.mpr less)
  have f := List.all_eq_true.mp g p (List.mem_range.mpr (by omega))
  have z := List.all_eq_true.mp f c (List.mem_range.mpr (by omega))
  have d := List.all_eq_true.mp z q (List.mem_range.mpr (by omega))
  have l := List.all_eq_true.mp d r (List.mem_range.mpr (by omega))
  simp only [validEdge,decide_eq_true_eq] at l
  rw [show 2*(q+p)-(r+3)=P by omega,show (q+c+1-r)/2=C by omega] at l
  have h := l ⟨hP,hC,u,v⟩
  have same (t : Nat) (small : t ≤ 2) (even : t=0 ∨ t=2) :
      level (level n+t) = level (n+t) := by
    unfold level
    repeat' first | split | omega
  unfold score at *
  rw [same 2 (by decide) (by decide),
    show level (level n) = level n by simpa using same 0 (by decide) (by decide)] at h
  exact h

def finalOK (p c q a : Nat) :=
  decide ((bal 0 p c (2*a) 0 → score 0 p c = 0) ∧
          (bal 1 p c (3*q) (2*a) → score 1 p c ≤ dropBit 0 q))

theorem endings : (List.range 5).all (fun p => (List.range 3).all (fun c =>
    (List.range 3).all (fun q => (List.range 2).all (finalOK p c q)))) = true := by
  decide +kernel

theorem ends {p c q a : Nat}
    (hp : p ≤ 4) (hc : c ≤ 2) (hq : q ≤ 2) (ha : a ≤ 1) :
    (bal 0 p c (2*a) 0 → score 0 p c = 0) ∧
    (bal 1 p c (3*q) (2*a) → score 1 p c ≤ dropBit 0 q) := by
  have f := List.all_eq_true.mp endings p (List.mem_range.mpr (by omega))
  have z := List.all_eq_true.mp f c (List.mem_range.mpr (by omega))
  have d := List.all_eq_true.mp z q (List.mem_range.mpr (by omega))
  have ha' := List.all_eq_true.mp d a (List.mem_range.mpr (by omega))
  simpa only [finalOK,decide_eq_true_eq] using ha'

theorem hollow {m w : Word 2} {qs rs : List Nat} {n p c : Nat}
    (h : m.length ≤ 1) (g : w.length ≤ 1)
    (x : span m qs = n+1) (y : span w rs = n)
    (a : 0 < count 2 qs 0) (b : 0 < count 2 rs 0)
    (hp : p ≤ 4) (hc : c ≤ 2)
    (eq : bal n p c (image m qs) (image w rs)) :
    score n p c ≤ loss qs 0 + loss rs 0 := by
  induction rs generalizing n p c qs with
  | nil =>
    simp only [span,List.length_nil] at x y
    cases qs with
    | nil =>
      simp only [List.length_nil] at x
      obtain rfl : n = 0 := by omega
      obtain rfl : w = [] := by apply List.eq_nil_of_length_eq_zero; omega
      obtain ⟨u,rfl⟩ : ∃ u, m = [u] := by
        cases m with
        | nil => simp at x
        | cons u t =>
          rw [List.length_cons] at x
          exact ⟨u,by rw [show t = [] by apply List.eq_nil_of_length_eq_zero; omega]⟩
      have e : bal 0 p c (2*u.val) 0 := by
        simpa [bal,image,mirrorSum,value,fromLow,Nat.two_mul] using eq
      rw [(ends hp hc (by decide : 0 ≤ 2) (show u.val ≤ 1 by omega)).1 e]
      omega
    | cons q qs =>
      rw [List.length_cons] at x
      obtain rfl : n = 1 := by omega
      obtain rfl : m = [] := by apply List.eq_nil_of_length_eq_zero; omega
      obtain rfl : qs = [] := by apply List.eq_nil_of_length_eq_zero; omega
      obtain ⟨u,rfl⟩ : ∃ u, w = [u] := by
        cases w with
        | nil => simp at y
        | cons u t =>
          rw [List.length_cons] at y
          exact ⟨u,by rw [show t = [] by apply List.eq_nil_of_length_eq_zero; omega]⟩
      have e : bal 1 p c (3*q) (2*u.val) := by
        have l : image ([] : Word 2) [q] = 3*q := by
          simp [image,span,layer,mirrorSum,value,fromLow]; omega
        rw [l] at eq
        simpa [bal,image,mirrorSum,value,fromLow,Nat.two_mul] using eq
      simpa [loss] using (ends hp hc (info a).2.1 (show u.val ≤ 1 by omega)).2 e
  | cons r rs ih =>
    rw [spanCons] at y
    cases qs with
    | nil => simp [span] at x; omega
    | cons q qs =>
      rw [spanCons] at x
      subst n
      have len : span m qs = span w rs + 1 := by omega
      obtain ⟨_,u,l⟩ := info a
      obtain ⟨_,v,k⟩ := info b
      have outer := smallImage h l
      rw [len] at outer
      rw [image,image,len] at eq
      obtain ⟨P,C,Pb,Cb,s,t,rest⟩ := inward hc u v outer (smallImage g k) eq
      have cost := advance (span w rs) hp hc u v Pb Cb s t
      have inside := ih len rfl l k Pb Cb rest
      rw [loss,loss]
      omega

theorem rim {m w : Word 2} {qs rs : List Nat} {n : Nat}
    (h : m.length ≤ 1) (g : w.length ≤ 1)
    (x : span m qs = n+3) (y : span w rs = n+2)
    (a : 0 < count 2 qs 1) (b : 0 < count 2 rs 1)
    (eq : image m qs = image w rs) :
    2 + score n 4 1 ≤ loss qs 1 + loss rs 1 := by
  cases qs with
  | nil => simp [span] at x; omega
  | cons q qs =>
    cases rs with
    | nil => simp [span] at y; omega
    | cons r rs =>
      rw [spanCons] at x y
      have lx : span m qs = n+1 := by omega
      have ly : span w rs = n := by omega
      obtain ⟨f,u,l⟩ := info a
      obtain ⟨j,v,k⟩ := info b
      have dx := smallImage h l
      have dy := smallImage g k
      rw [lx] at dx
      rw [ly] at dy
      rw [image,image,lx,ly] at eq
      have e : bal (n+2) 3 1 (layer 2 (n+1) q (image m qs)) (layer 2 n r (image w rs)) :=
        by rw [bal,eq]
      obtain ⟨P,C,Pb,Cb,s,t,rest⟩ := inward (by decide : 1 ≤ 2) u v dx dy e
      have Hp : P = 4 := by omega
      have Hc : C = 1 := by omega
      subst P C
      have inside := hollow h g lx ly l k Pb Cb rest
      simp [loss,dropBit]
      omega

theorem combined {d y A B : Nat} (wide : 17 ≤ d)
    (long : manyAt d y A) (short : manyAt (d-1) y B) :
    A*B ≤ 2^(2*((d-11)/2)+1) ∧ min A B ≤ 2^((d-11)/2) := by
  by_cases az : A = 0
  · simp [az]
  by_cases bz : B = 0
  · simp [bz]
  obtain ⟨m,qs,h,x,s,a,u⟩ := describe (by omega) (by omega) long
  obtain ⟨w,rs,g,z,t,b,v⟩ := describe (by omega) (by omega) short
  have cost := rim (n:=d-3) h g (by omega) (by omega) a b (s.trans t.symm)
  have k : 2+score (d-3) 4 1 = 9+(d-3)%2 := by
    have l : level (d-3) = 14+(d-3)%2 := by unfold level; split <;> omega
    unfold score
    rw [l]
    rcases (show (d-3)%2 = 0 ∨ (d-3)%2 = 1 by omega) with j|j <;> rw [j] <;> decide
  rw [k] at cost
  have e : qs.length+rs.length ≤ (2*((d-11)/2)+1) + (loss qs 1+loss rs 1) := by
    unfold span at x z
    omega
  constructor
  case right =>
    have part {n : Nat} {l : List Nat} (j : n ≤ count 2 l 1)
        (pos : 0 < count 2 l 1) (f : l.length ≤ (d-11)/2 + loss l 1) :
        n ≤ 2^((d-11)/2) := by
      apply Nat.le_trans j
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=loss l 1) (by decide : 0 < 2))
      rw [powers pos,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) f
    by_cases big : qs.length ≤ (d-11)/2 + loss qs 1
    · exact Nat.le_trans (Nat.min_le_left _ _) (part u a big)
    · exact Nat.le_trans (Nat.min_le_right _ _) (part v b (by omega))
  apply Nat.le_trans (Nat.mul_le_mul u v)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=loss qs 1+loss rs 1) (by decide : 0 < 2))
  rw [← Nat.pow_add]
  refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) e)
  rw [Nat.pow_add,Nat.pow_add,← powers a,← powers b]
  exact Nat.le_of_eq (by ac_rfl)

#print axioms combined

end BinaryPeak
