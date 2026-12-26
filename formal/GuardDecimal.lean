import GuardCompare

/-!
A concrete reference at 175 additions gives a longer guarantee both
for the 1,000-digit comparison and for every k >= 100.
-/
namespace Guard
open Middle (width)
open Maximum (coefficient seed)
open Ordinary (orbit rev)
private theorem hb : 1 < 10 := by decide

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem decimal_coefficient : coefficient hb 175 =
    861025486126905516173939716155466891900701336438491960627385491269415369842 := by
  decide +kernel

theorem ref_size {k : Nat} (fit : 75 ≤ k) :
    width hb (ref 10 k 175) = k+1+75 := by
  have s : width hb (coefficient hb 175) = 75 := by
    rw [decimal_coefficient]
    decide +kernel
  unfold ref
  rw [Maximum.follows hb (by omega) (by omega),Maximum.size hb (by omega) (by omega),s]

theorem exact_bound {k t : Nat} (fit : 100 ≤ k) (h : t ≤ 175 ∨ 5*t ≤ 8*k+66) :
    t+4*gain hb k t ≤ 4*k+gain hb k t := by
  by_cases early : t ≤ 175
  · have le : width hb (ref 10 k t) ≤ width hb (ref 10 k 175) := by
      have x := (Middle.growth hb
        (Ordinary.increasing hb (Maximum.positive hb (D:=k+1) (by omega)) t).1
        (k:=4) (by decide) (175-t)).1
      rw [←Middle.shift,Nat.add_sub_of_le early] at x
      exact x
    rw [len,ref_size (by omega)] at le
    omega
  have a := Maximum.growth hb (by decide)
    (Middle.positive hb (n:=ref 10 k 175) (by rw [len]; omega)) (t-175)
  have v := Maximum.rate_max hb (ref 10 k 175)
  have e : orbit 10 (ref 10 k 175) (t-175) = ref 10 k t := by
    unfold ref Maximum.term
    rw [←Middle.shift,Nat.add_sub_of_le (by omega)]
  rw [e,len,ref_size (by omega)] at a
  omega

theorem nines {k t n : Nat} (fit : 100 ≤ k) (ends : Ends hb n k)
    (time : 0 < t) (bound : t ≤ 175 ∨ 5*t ≤ 8*k+66) :
    orbit 10 n t ≠ rev 10 (orbit 10 n t) :=
  protected_time hb (by decide) (r:=4) (by decide) (by decide) ends time (exact_bound fit bound)

theorem long_comparison {k t u : Nat} {X Y : Coded.Word 10}
    (fit : 100 ≤ k) (eq : X.length = Y.length) (h : t ≤ 175 ∨ 5*t ≤ 8*k+66) :
    Comparison hb k u t X Y :=
  comparison_at hb (r:=4) (by decide) (by omega) eq (by decide) (by decide) (exact_bound fit h)

theorem thousand {X Y : Coded.Word 10} (x : X.length = 399) (y : Y.length = 399) :
    Comparison hb 100 0 175 X Y :=
  long_comparison (by decide) (x.trans y.symm) (Or.inl (by decide))

#print axioms Guard.decimal_coefficient
#print axioms Guard.nines
#print axioms Guard.long_comparison
#print axioms Guard.thousand
end Guard
