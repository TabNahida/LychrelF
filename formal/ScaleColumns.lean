import ScaleDigits

/-! Column arithmetic on bivariate affine forms with fixed carries. -/
namespace ScaleDigits

def column (B d e : Digit) (k : Nat) : Option (Digit × Nat) :=
  let a := d.a+e.a+k
  let h := d.h+e.h
  let v := d.v+e.v
  if a < B.a then some (⟨a,h,v⟩,0)
  else if B.h ≤ h && B.v ≤ v then some (⟨a-B.a,h-B.h,v-B.v⟩,1)
  else none

def columns (B : Digit) : Tape → Tape → Nat → Option Tape
  | [],[],k => some (if k=0 then [] else [⟨k,0,0⟩])
  | d :: x, e :: y, k =>
    match column B d e k with
    | none => none
    | some (f,l) =>
      match columns B x y l with
      | none => none
      | some z => some (f :: z)
  | _,_,_ => none

variable {b k l i j : Nat} {B d e f : Digit} {x y z : Tape}

theorem column_value (h : column B d e k = some (f,l)) (i j : Nat) :
    d.atUV i j + e.atUV i j + k = f.atUV i j + B.atUV i j * l := by
  simp only [column] at h
  split at h
  · cases h
    simp only [Digit.atUV,Nat.add_mul,Nat.mul_zero]
    omega
  · split at h
    · rename_i a w
      simp only [Bool.and_eq_true,decide_eq_true_eq] at w
      cases h
      simp only [Digit.atUV,Nat.sub_mul,Nat.add_mul,Nat.mul_one]
      have := Nat.mul_le_mul_right i w.1
      have := Nat.mul_le_mul_right j w.2
      simp only [Nat.add_mul] at *
      omega
    · contradiction

theorem columns_value (eq : B.atUV i j = b) (h : columns B x y k = some z) :
    readLow b (showAt x i j) + readLow b (showAt y i j) + k =
      readLow b (showAt z i j) := by
  induction x generalizing y k z with
  | nil =>
    cases y with
    | nil =>
      simp only [columns,Option.some.injEq] at h
      subst z
      split <;> simp_all [showAt,Digit.atUV,readLow]
    | cons => simp [columns] at h
  | cons d x ih =>
    cases y with
    | nil => simp [columns] at h
    | cons e y =>
      simp only [columns] at h
      split at h
      · contradiction
      · rename_i f l col
        split at h
        · contradiction
        · rename_i w rest
          cases h
          have aa := column_value col i j
          rw [eq] at aa
          have bb := congrArg (b*·) (ih rest)
          simp only [Nat.mul_add] at bb
          simp only [showAt] at bb
          simp only [showAt,List.map_cons,readLow]
          omega

end ScaleDigits
