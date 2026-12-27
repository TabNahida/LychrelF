import ScaleView
import ScaleRim
import ScaleOne
import ScaleTwo
import ScaleRight
import ScaleBlank

/-!
One changed digit can decide a palindrome despite identical ends and the
same eight tight length gaps. This is a finite statement at every exponent.
-/
namespace ScaleDigits
set_option maxHeartbeats 500000

variable {b L D : Nat} {u v : Row}

theorem minimum (hl : 5≤L) : 31 ≤ 2^L-1 := by
  have := Nat.pow_le_pow_right (n:=2) (by decide) hl
  omega

theorem base_ok (hl : 5≤L) : 1 < 2^L-1 := by have := minimum hl; omega

theorem exterior_valid (hb : 31≤b) : legal b (outerRow b) := by
  intro d mem
  simp [outerRow] at mem
  omega

theorem exterior_off (b : Nat) : ¬reflect (outerRow b) := by
  intro h
  have q := congrArg List.head? h
  change some 1 = some 0 at q
  contradiction

theorem ready (hb : 31≤b) (hu : legal b u) (hv : legal b v) (len : u.length=v.length) :
    State b 27 .quiet (outerRow b) u v := by
  exact ⟨rfl,len,exterior_valid hb,hu,hv,Nat.zero_lt_one,by simp,by simp [exterior_off],
    by simp,by simp⟩

theorem delta (k : Nat) (len : u.length=v.length)
    (d : number b v = number b u + b^8) :
    number b (fill 27 k (outerRow b) v) =
      number b (fill 27 k (outerRow b) u) + b^(35+k) := by
  have low : ((outerRow b).drop 27).length = 27 := rfl
  simp only [fill,wrap,number_append,List.length_append,pad_len,number_pad,len,d,low]
  rw [show 35+k=8+k+27 by omega,Nat.pow_add b (8+k) 27,Nat.pow_add b 8]
  grind

theorem odd (hl : 5≤L) (k : Nat) :
    ∃ n, Twins (base_ok hl) L (71+2*k) (27+k) n (n+(2^L-1)^(35+k)) := by
  let b := 2^L-1
  have hb : 31≤b := minimum hl
  have vu : legal b (middleRow [1]) := by
    intro d m; simp [middleRow] at m; omega
  have vv : legal b (middleRow [2]) := by
    intro d m; simp [middleRow] at m; omega
  have d : number b (middleRow [2]) = number b (middleRow [1]) + b^8 := by
    change number b (wrap 8 [2]) = number b (wrap 8 [1]) + b^8
    simp only [wrap,number_append,number_pad,pad_len]
    simp [number,readLow];grind
  have h := simultaneous (a:=27) (u:=outerRow b) (base_ok hl) hl (by decide)
    (ready hb vu vv rfl) k (D:=71+2*k) rfl
    (Block.rim_ok hl) (Block.one_ok hl) (Block.two_ok hl)
  rw [delta (b:=b) k (by rfl) d] at h
  exact ⟨_,h⟩

theorem even (hl : 5≤L) (k : Nat) :
    ∃ n, Twins (base_ok hl) L (72+2*k) (27+k) n (n+(2^L-1)^(35+k)) := by
  let b := 2^L-1
  have hb : 31≤b := minimum hl
  have vu : legal b (middleRow [0,0]) := by
    intro d m; simp [middleRow] at m; omega
  have vv : legal b (middleRow [0,1]) := by
    intro d m; simp [middleRow] at m; omega
  have d : number b (middleRow [0,1]) = number b (middleRow [0,0]) + b^8 := by
    change number b (wrap 8 [0,1]) = number b (wrap 8 [0,0]) + b^8
    simp only [wrap,number_append,number_pad,pad_len]
    simp [number,readLow]
  have h := simultaneous (a:=27) (u:=outerRow b) (base_ok hl) hl (by decide)
    (ready hb vu vv rfl) k (D:=72+2*k) rfl
    (Block.rim_ok hl) (Block.blank_ok hl) (Block.oddEnd_ok hl)
  rw [delta (b:=b) k (by rfl) d] at h
  exact ⟨_,h⟩

/-- The first and last floor((D−17)/2) positions coincide at all times
from 0 to 8L+1. In the same window the left orbit has exactly one
palindrome (at 2L) and the right orbit has none. -/
theorem every_width (hl : 5≤L) (hd : 71≤D) :
    ∃ n, Twins (base_ok hl) L D ((D-17)/2) n (n+(2^L-1)^((D-1)/2)) := by
  let k := (D-71)/2
  have w : (D-17)/2 = 27+k := by omega
  have m : (D-1)/2 = 35+k := by omega
  rw [w,m]
  rcases show D=71+2*k ∨ D=72+2*k by omega with f|f
  · rw [f];exact odd hl k
  · rw [f];exact even hl k

end ScaleDigits
