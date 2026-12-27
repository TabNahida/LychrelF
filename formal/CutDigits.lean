import CutShape

/-! Integer formulas for complementary digits, the alternating chunks
and the middle of a moving cut. Lengths count even leading zeros. -/
namespace PowerCuts
open PowerBases RadixShift
set_option maxHeartbeats 1400000
variable {b t : Nat} {u v : List Nat}

def num (b : Nat) (s : List Nat) : Int := PowerBases.read b s
def bar (b : Nat) (s : List Nat) := s.map fun d => b-1-d
def blank (k : Nat) := List.replicate k 0

theorem cat (b : Nat) (u v : List Nat) :
    num b (u++v) = num b u * (b:Int)^v.length + num b v := by
  simp [num,readAppend]

theorem joint : allowed b (u++v) ↔ allowed b u ∧ allowed b v := by
  simp [allowed]
  grind

theorem validBar (hb : 1 < b) (u : List Nat) : allowed b (bar b u) := by
  simp [allowed,bar]
  grind

theorem validBlank (hb : 1 < b) (k : Nat) : allowed b (blank k) := by
  simp [allowed,blank]
  grind

theorem validRun (hb : 1 < b) (k : Nat) : allowed b (run b k) := by
  simp [allowed,run]
  grind

@[simp] theorem lenBar (b : Nat) (u : List Nat) : (bar b u).length = u.length :=
  List.length_map _
@[simp] theorem lenBlank (k : Nat) : (blank k).length = k := by simp [blank]

theorem turnBar (b : Nat) (u : List Nat) : (bar b u).reverse = bar b u.reverse := by
  simp [bar]

theorem twice (h : allowed b u) : bar b (bar b u) = u := by
  simp only [bar,List.map_map]
  apply List.map_congr_left (g:=id) (by intros; simp; grind [allowed]) |>.trans
  simp

theorem twiceTurn (h : allowed b u) : bar b (bar b u.reverse) = u.reverse :=
  twice (by simpa [allowed] using h)

theorem barCat (b : Nat) (u v : List Nat) :
    bar b (u++v) = bar b u ++ bar b v := List.map_append

theorem barBlank (b k : Nat) : bar b (blank k) = run b k := by
  simp [blank,bar,run]

theorem barRun (b k : Nat) : bar b (run b k) = blank k := by
  simp [blank,bar,run]

theorem zeroValue (b k : Nat) : num b (blank k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show blank (k+1) = 0::blank k from List.replicate_succ]
    simpa [num,PowerBases.read] using ih

theorem maxValue (hb : 1 < b) (k : Nat) :
    num b (run b k) = (b:Int)^k-1 := by
  have pos := Nat.pow_pos (n:=k) (show 0 < b by omega)
  simp [num,readRun hb,Int.ofNat_sub (show 1 ≤ b^k by omega)]

theorem complement (a : allowed b u) :
    num b (bar b u) = (b:Int)^u.length - 1 - num b u := by
  induction u with
  | nil => simp [bar,num,PowerBases.read]
  | cons d ds ih =>
    have h := a d (by simp)
    have e := ih (fun x k => a x (List.mem_cons_of_mem _ k))
    simp only [bar,num] at e ⊢
    simp only [List.map_cons,PowerBases.read,List.length_cons,List.length_map,
      Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.ofNat_sub (show d ≤ b-1 by omega),
      Int.ofNat_sub (show 1 ≤ b by omega),e]
    grind -verbose

/-- A chunk of length k+3. The alternating partner is its complement. -/
def chunk (b k : Nat) := [1,0] ++ run b (k+1)

theorem chunkOK (hb : 1 < b) (k : Nat) : allowed b (chunk b k) := by
  rw [chunk,joint]
  exact ⟨by simp [allowed]; omega,validRun hb _⟩

theorem chunkSize (b k : Nat) : (chunk b k).length = k+3 := by
  simp [chunk,size]

theorem chunkValue (hb : 1 < b) (k : Nat) :
    num b (chunk b k) = ((b:Int)+1)*b^(k+1)-1 := by
  rw [chunk,cat,size,maxValue hb]
  simp [num,PowerBases.read]
  grind -verbose

theorem chunkBack (hb : 1 < b) (k : Nat) :
    num b (bar b (chunk b k)).reverse = (b:Int)^2-2 := by
  rw [chunk,barCat,barRun,List.reverse_append,
    show (blank (k+1)).reverse = blank (k+1) by simp [blank],cat,zeroValue]
  simp [num,bar,PowerBases.read,Int.ofNat_sub (show 1 ≤ b-1 by omega),
    Int.ofNat_sub (show 1 ≤ b by omega)]
  grind -verbose

def mark (b t : Nat) : Nat → List Nat
  | 0 => if 2*t=b then [t-1,b-1,t-1] else [b-t,b-1-2*t,b-1-t]
  | h+1 => [b-t,b-1-t] ++ run b h ++ [b-1-t,b-1-t]

theorem markSize (b t h : Nat) : (mark b t h).length = h+3 := by
  cases h with
  | zero => rw [mark]; split <;> rfl
  | succ h => simp [mark,size]

theorem markOK (ht : 0 < t) (lt : 2*t ≤ b) (h : Nat) : allowed b (mark b t h) := by
  cases h with
  | zero => rw [mark]; split <;> simp [allowed] <;> omega
  | succ h =>
    rw [mark,joint,joint]
    exact ⟨⟨by simp [allowed]; omega,validRun (by omega) _⟩,by simp [allowed]; omega⟩

local macro "arithmetic_digits" : tactic =>
  `(tactic| (try subst b
             simp only [num,List.reverse_cons,List.reverse_nil,List.append_nil,List.nil_append,
             List.cons_append,List.length_cons,List.length_nil,List.length_append,size,
             PowerBases.read,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Nat.add_assoc]
             repeat rw [Int.ofNat_sub (by omega)]
             simp [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             grind -verbose))

theorem markValue (ht : 0 < t) (lt : 2*t ≤ b) (h : Nat) :
    num b (mark b t h) + 1 = ((b:Int)+1)*((b-t)*b^(h+1)-t) := by
  have hb : 1 < b := by omega
  cases h with
  | zero => rw [mark]; split <;> arithmetic_digits
  | succ h =>
    rw [mark,cat,cat,maxValue hb,size]
    arithmetic_digits

theorem delta (ht : 0 < t) (lt : 2*t ≤ b) (h : Nat) :
    num b (mark b t h) + num b (mark b t h).reverse - ((b:Int)^(h+3)-1) =
    if 2*t=b then -((b:Int)+1)*b^(Strip.gain h)
    else ((b:Int)+1)*((b-2*t)*b^(h+1)-2*t) := by
  have hb : 1 < b := by omega
  cases h with
  | zero => rw [mark,Strip.gain]; split <;> arithmetic_digits
  | succ h =>
    rw [mark,List.reverse_append,List.reverse_append,symmRun,cat,cat,cat,cat,maxValue hb,size]
    rw [Strip.gain]
    split <;> arithmetic_digits

end PowerCuts
