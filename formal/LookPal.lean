import LookTen
import MarkerHit

namespace DecimalRead
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

abbrev Visit (x : Nat) := T x=Ordinary.rev 10 (T x)

/-- Always test the first output. Bits 512 and up correspond to a gain. -/
def visits : Nat := 0x40000000000000000000000007c000000000000000000020000004e11fc000013b0011f4c00000000000000005c0001070010fc00000003000e103011fc0100440000000000

theorem pal_pair (p : Visit x) (i : Nat) :
    pair ten (T x) i = 2*low ten (T x) i := by
  by_cases a : i<W (T x)
  · have r := (Guard.pal_iff ten (T x)).mp p i a
    unfold pair
    omega
  have z := Guard.Budget.zeros (T x) i (show W (T x)≤i by omega)
  unfold pair
  omega

theorem small_hit (hx : 0<x) (h : Visit x) (g : G x=1) (i : Nat) :
    low ten (T x) i ≤ 2 := by
  have q : pair ten x i=0 ∨ pair ten x i=11 := by
    by_cases lt : i<W x
    · exact Marker.tall ten (by decide) hx g h lt
    have z := Guard.Budget.zeros x i (show W x≤i by omega)
    left; rw [pair,z.1,z.2]
  have a : lower ten x i ≤ 1 := Middle.bit_bound ten _ _
  rw [T,(lowEq x i).2]
  omega

theorem flat_all : each 9 (fun i => each 10 (fun j =>
    let z := possible mid 4 5 (2*(i+1)) (2*j)
    z &&& visits == z)) = true := by decide +kernel

theorem flat_hit (h : Visit x) (hx : 0<x) (g : G x=0) :
    visits.testBit (bits x 10) = true := by
  have a : A (T x)=2*L (T x) := pal_pair h 0
  have b : B (T x)=2*low ten (T x) 1 := pal_pair h 1
  have q := sumPos (pos hx)
  have u : 1≤L (T x) := by omega
  have v := smallL (T x)
  have w : low ten (T x) 1<10 := Middle.small ten _ _
  have t := extract (extract flat_all (show L (T x)-1 < 9 by omega)) w
  rw [Nat.sub_add_cancel u,←a,←b] at t
  rw [bits.eq_2 x 9,g,Nat.zero_mul,Nat.zero_add]
  exact bit_in (eq_of_beq t) (covers middle (pos hx) 5)

/-- After a growing palindrome, sums two columns in are small enough
to fix the second step. The eight bits after that are forced. -/
theorem next_all :
    each 3 (fun i => possible mid 4 4 4 (4*i) == 2^42) = true := by decide +kernel

theorem gain_hit (hx : 0<x) (h : Visit x) (g : G x=1) : bits x 10=554 := by
  have u : H (T x)=1 := (Middle.grows ten x hx).2 g
  have m : A (T x)=L (T x)+H (T x) := rfl
  have z : A (T x)=2*L (T x) := pal_pair h 0
  have a : A (T x)=2 := by omega
  have b : B (T x)=2*low ten (T x) 1 := pal_pair h 1
  have c : C (T x)=2*low ten (T x) 2 := pal_pair h 2
  have l := small_hit hx h g 1
  have r := small_hit hx h g 2
  have v := hiBound (T x) 3
  have e : upper ten (T x) 2 = 0 := by
    rw [(highEq _ 2 (pos hx)).1]
    change (C (T x)+upper ten (T x) 3)/10=0
    omega
  have f : upper ten (T x) 1=0 := by
    rw [(highEq _ 1 (pos hx)).1]
    change (B (T x)+upper ten (T x) 2)/10=0
    omega
  have g2 : G (T x)=0 := by
    rw [G,(highEq _ 0 (pos hx)).1]
    change (A (T x)+upper ten (T x) 1)/10=0
    omega
  have aa : A (T (T x))=4 := by rw [stepA (pos hx),a,f];rfl
  have bb : B (T (T x))=4*low ten (T x) 1 := by
    rw [stepB (pos hx),a,e,b]
    unfold two up
    split <;> omega
  have t := covers middle (pos (pos hx)) 4
  have m8 : bits (T (T x)) 8=42 := by
    have w := extract next_all (show low ten (T x) 1<3 by omega)
    rw [aa,bb,eq_of_beq w] at t
    rw [Nat.testBit_two_pow] at t
    simpa [eq_comm] using t
  rw [bits.eq_2 x 9,g,bits.eq_2 (T x) 8,g2,m8]

theorem visit_in (hx : 0<x) (h : Visit x) :
    visits.testBit (bits x 10) = true := by
  rcases Middle.bit ten (n:=x) (j:=0) with g|g
  · exact flat_hit h hx g
  rw [gain_hit hx h g]
  decide +kernel

theorem visit_count : ((List.range 1024).filter visits.testBit).length=68 := by decide +kernel

end DecimalRead
