import ScalePlan

/-! Five input blocks suffice for both parities of width. -/
namespace ScaleDigits

inductive Block where
  | rim | one | two | oddEnd | blank
deriving DecidableEq

def Block.part : Block → Part
  | .rim => edge 27
  | .one | .blank => tile true
  | .two | .oddEnd => tile false

def outerRow (b : Nat) : Row :=
  [1,0,b-3,b-7,b-1,0,b-25,0,b-12,0,b-29] ++ List.replicate 32 0 ++
  [b-1,24,b-1,11,b-1,20,b-1,b-1,b-1,0,0]

def middleRow (x : Row) := List.replicate 8 0 ++ x ++ List.replicate 8 0

def Block.row (b : Nat) : Block → Row
  | .rim => outerRow b
  | .one => middleRow [1]
  | .two => middleRow [2]
  | .oddEnd => middleRow [0,1]
  | .blank => middleRow [0,0]

def fixed (z : Nat) : Digit := ⟨z,0,0⟩
def down (m h d : Nat) : Digit := ⟨m-1-d,h,h⟩

def Block.tape (m h : Nat) : Block → Tape
  | .rim =>
    let z := down m h
    [fixed 1,fixed 0,z 3,z 7,z 1,fixed 0,z 25,fixed 0,z 12,fixed 0,z 29] ++
    List.replicate 32 zeroD ++
    [z 1,fixed 24,z 1,fixed 11,z 1,fixed 20,z 1,z 1,z 1,fixed 0,fixed 0]
  | w => (w.row (m-1)).map fixed

@[simp] theorem fixed_eval (d i j : Nat) : (fixed d).atUV i j = d := by
  simp [fixed,Digit.atUV]

theorem down_eval {m : Nat} (hm : 32 ≤ m) (n d : Nat) (hd : d ≤ 29) :
    (down m m d).atUV 0 (2^n-1) = m*2^n-1-d := by
  have a := Nat.mul_le_mul_left m (Nat.one_le_pow n 2 (by decide))
  simp only [down,Digit.atUV,Nat.mul_zero,Nat.add_zero,Nat.mul_sub,Nat.mul_one] at *
  omega

theorem Block.symbols (k : Block) {m : Nat} (hm : 32 ≤ m) (n : Nat) :
    atN (k.tape m m) n = k.row (m*2^n-1) := by
  cases k <;> simp [tape,row,outerRow,middleRow,atN,showAt,down_eval hm] <;> decide

theorem Block.constants (k : Block) (m : Nat) :
    showAt (k.tape m 0) 0 0 = k.row (m-1) := by
  cases k <;> simp [tape,row,outerRow,middleRow,showAt,down,Digit.atUV,
    fixed,zeroD]

def Block.test (k : Block) (L : Nat) : Bool :=
  checkLine (fixed (2^L-1)) k.part (k.tape (2^L) 0) (plan L)

def Block.works (k : Block) (L : Nat) :=
  ∃ y, Line (2^L-1) k.part (k.row (2^L-1)) (plan L) y

theorem certified {k : Block} {L : Nat} {s : List Patch} (hl : 5 ≤ L)
    (lower : ∀ n, 5 ≤ n → n<23 → k.test n)
    (upper : complete (2^23) k.part (k.tape (2^23) (2^23)) 23 s) : k.works L := by
  unfold Block.works
  by_cases h : L<23
  · have q := concrete (lower L hl h) (fixed_eval _ 0 0)
    rwa [Block.constants] at q
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 23 ≤ L by omega)
    have q := allScales (by decide) upper n
    rw [Block.symbols _ (by decide)] at q
    rw [Nat.pow_add]
    exact q

end ScaleDigits
