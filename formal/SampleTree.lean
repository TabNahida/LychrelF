import SampleRow

/-! A partition of the width bits has an integer numerator with
denominator 1000 per bit. Check a short strategy with exact costs.
The choice of partition need not be optimal. -/
namespace DecimalSample

abbrev Bits := List Nat

/-- 1000^4 times 99999/10000. The slack matters at four logarithms. -/
def scale : Nat := 9999900000000

def credit : Nat → Nat
  | 1 => 36
  | 2 => 33
  | 3 => 27
  | 4 => 19
  | 5 => 26
  | 6 => 18
  | 7 => 14
  | 8 => 16
  | 9 => 19
  | 10 => 10
  | 11 => 10
  | 12 => 15
  | 13 => 11
  | 14 => 23
  | 15 => 17
  | 16 => 16
  | 17 => 10
  | 18 => 13
  | _ => 0

def price : Bits → Nat
  | [0] => 2429
  | [1] => 2059
  | [0,0] => 4000
  | [0,1] => 3378
  | [1,0] => 3278
  | [1,1] => 3317
  | [0,0,0] => 6817
  | [0,0,1] => 5643
  | [0,1,0] => 5590
  | [1,0,0] => 5064
  | [1,0,1] => 4977
  | [1,0,0,0] => 9372
  | [1,1,0,0] => 9223
  | _ => 0

def pick : Bits → Nat
  | [0] => 1
  | [1] => 1
  | [0,0] => 2
  | [0,1] => 2
  | [1,0] => 2
  | [1,1] => 2
  | [0,1,1] => 2
  | [1,1,0] => 1
  | [0,0,0,0] => 2
  | [0,0,0,1] => 2
  | [0,0,1,0] => 2
  | [0,1,0,0] => 1
  | [0,1,0,1] => 2
  | [0,1,1,1] => 2
  | [1,0,0,0] => 4
  | [1,0,1,0] => 2
  | [1,1,0,0] => 4
  | [0,0,0,0,1] => 2
  | [0,0,1,0,0] => 2
  | [0,1,1,1,0] => 2
  | [1,0,1,0,0] => 2
  | [1,1,0,0,0] => 1
  | [0,0,0,0,1,1] => 2
  | [0,1,1,1,0,0] => 2
  | [1,0,0,0,1,1] => 4
  | [0,0,0,0,1,1,1] => 2
  | [0,0,1,0,0,1,0] => 2
  | [0,1,0,0,0,0,1] => 1
  | [0,1,0,0,0,1,0] => 1
  | [0,1,1,1,0,0,0] => 2
  | [1,0,0,0,0,1,0] => 4
  | [1,0,0,0,1,0,0] => 4
  | [1,0,0,0,1,0,1] => 4
  | [0,0,0,0,1,1,1,0] => 2
  | [0,0,0,0,1,1,1,0,0] => 2
  | [0,0,0,0,1,1,1,0,0,0] => 2
  | [0,1,0,0,0,0,1,0,1,0] => 1
  | [1,0,0,0,0,1,0,1,0,1] => 4
  | _ => 3

def offer : Nat → Bits → Nat
  | _, [] => 1
  | 0, _::_ => 0
  | n+1, w@(_::_) =>
    let k := pick w
    price (w.take k)*1000^((w.take k).length-1)*offer n (w.drop k)

def rise (s h : Nat) := (s+h)/10

def head (s h : Nat) := if rise s h = 0 then 2*s+h else s%10+1

def tree : Nat → Nat → Nat → Bits → Bool
  | 0, _, _, _ => false
  | n+1, a, s, w =>
    let v := offer 11 w
    let lim := credit a * scale^w.length
    decide (0 < v) &&
      (decide (w ≠ [] ∧ v^4 * credit s ≤ lim) ||
        (decide (4*v^4 ≤ lim) &&
          (tree n a (head s 0) (w++[rise s 0]) &&
           tree n a (head s 1) (w++[rise s 1]))))

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem start1 : tree 12 1 1 [] = true := by decide +kernel
theorem start2 : tree 12 2 2 [] = true := by decide +kernel
theorem start3 : tree 12 3 3 [] = true := by decide +kernel
theorem start4 : tree 12 4 4 [] = true := by decide +kernel
theorem start5 : tree 12 5 5 [] = true := by decide +kernel
theorem start6 : tree 12 6 6 [] = true := by decide +kernel
theorem start7 : tree 12 7 7 [] = true := by decide +kernel
theorem start8 : tree 12 8 8 [] = true := by decide +kernel
theorem start9 : tree 12 9 9 [] = true := by decide +kernel
theorem start10 : tree 12 10 10 [] = true := by decide +kernel
theorem start11 : tree 12 11 11 [] = true := by decide +kernel
theorem start12 : tree 12 12 12 [] = true := by decide +kernel
theorem start13 : tree 12 13 13 [] = true := by decide +kernel
theorem start14 : tree 12 14 14 [] = true := by decide +kernel
theorem start15 : tree 12 15 15 [] = true := by decide +kernel
theorem start16 : tree 12 16 16 [] = true := by decide +kernel
theorem start17 : tree 12 17 17 [] = true := by decide +kernel
theorem start18 : tree 12 18 18 [] = true := by decide +kernel

theorem certified (s : Nat) (p : 0 < s) (q : s ≤ 18) :
    tree 12 s s [] = true ∧ 0 < credit s := by
  have rel : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 := by omega
  rcases rel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨start1,by decide⟩
  · exact ⟨start2,by decide⟩
  · exact ⟨start3,by decide⟩
  · exact ⟨start4,by decide⟩
  · exact ⟨start5,by decide⟩
  · exact ⟨start6,by decide⟩
  · exact ⟨start7,by decide⟩
  · exact ⟨start8,by decide⟩
  · exact ⟨start9,by decide⟩
  · exact ⟨start10,by decide⟩
  · exact ⟨start11,by decide⟩
  · exact ⟨start12,by decide⟩
  · exact ⟨start13,by decide⟩
  · exact ⟨start14,by decide⟩
  · exact ⟨start15,by decide⟩
  · exact ⟨start16,by decide⟩
  · exact ⟨start17,by decide⟩
  · exact ⟨start18,by decide⟩

end DecimalSample
