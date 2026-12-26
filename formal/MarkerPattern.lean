import MarkerRun
import MarkerStrip
import MarkerBound

/-!
Two concrete non-overlapping patterns. Read the floor(D/2) independent
pair sums of a D-digit word, ignoring the middle digit for D odd.
-/
namespace Marker.Pattern
open Middle (width pair)
open Ordinary (orbit rev)
open Count (hits Separate)
abbrev W := List Nat
def atSum (l : W) (j : Nat) := l[j]?.getD 0
def trace {b : Nat} (hb : 1 < b) (n : Nat) : W :=
  List.ofFn (n:=width hb n / 2) fun i => pair hb n i.val

theorem at_drop {w j : Nat} (p : j < w) (l : W) (i : Nat) :
    atSum ((l.drop i).take w) j = atSum l (i+j) := by
  rw [atSum,List.getElem?_take_of_lt p,List.getElem?_drop,atSum]

theorem at_trace {b n i w : Nat} (hb : 1 < b) (fit : w ≤ ((trace hb n).drop i).length)
    {j : Nat} (small : j < w) :
    atSum (((trace hb n).drop i).take w) j = pair hb n (i+j) ∧ i+j < width hb n := by
  simp only [trace,List.length_drop,List.length_ofFn] at fit
  have hj : i+j < width hb n/2 := by omega
  rw [at_drop small]
  simp [atSum,trace,hj]
  omega

def run (b L : Nat) (l : W) :=
  decide (b ≤ atSum l 0) && decide (atSum l 1 < b-1) &&
  decide (atSum l (L+2) < b-1) &&
  (List.range L).all (fun j => decide (atSum l (j+2) = b-1)) &&
  (List.range (L+3)).any (fun j => decide (atSum l j % 2 = 1))

theorem run_iff {b L : Nat} {l : W} : run b L l = true ↔
    b ≤ atSum l 0 ∧ atSum l 1 < b-1 ∧ atSum l (L+2) < b-1 ∧
    (∀ j, j < L → atSum l (j+2) = b-1) ∧
    ∃ j, j < L+3 ∧ atSum l j % 2 = 1 := by
  simp only [run,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    List.any_eq_true,and_assoc]

theorem run_separate {b : Nat} (hb : 1 < b) (L : Nat) : Separate (L+3) (run b L) := by
  intro l h j hj small
  simp only [hits,Bool.and_eq_true,decide_eq_true_eq,run_iff] at h
  apply Bool.eq_false_iff.mpr
  intro other
  simp only [hits,Bool.and_eq_true,decide_eq_true_eq,run_iff] at other
  have f := other.2.1
  have large : b ≤ atSum (l.take (L+3)) j := by
    rw [at_drop (by omega : 0 < L+3),Nat.add_zero] at f
    rwa [atSum,List.getElem?_take_of_lt small]
  obtain ⟨_,_,left,right,center,_⟩ := h
  by_cases e : j = 1
  · subst j; omega
  by_cases z : j = L+2
  · subst j; omega
  have := center (j-2) (by omega)
  rw [show j-2+2 = j by omega] at this
  omega

variable {b : Nat} (hb : 1 < b)

theorem run_sound {n i L : Nat} (h : hits (L+3) (run b L) ((trace hb n).drop i)) :
    Run hb n (i+1) L ∧ Big hb n ∧ n ≠ rev b n := by
  simp only [hits,Bool.and_eq_true,decide_eq_true_eq,run_iff] at h
  obtain ⟨fit,a,left,right,f,j,v,odd⟩ := h
  have r := at_trace hb fit (j:=L+2) (by omega)
  have l := at_trace hb fit (j:=1) (by omega)
  have p := at_trace hb fit (j:=0) (by omega)
  have y := at_trace hb fit v
  rw [r.1,show i+(L+2) = i+1+L+1 by omega] at right
  rw [l.1] at left
  rw [p.1] at a
  refine ⟨⟨by omega,left,right,?_⟩,⟨_,p.2,a⟩,?_⟩
  · intro x lo hi
    have q := f (x-i-2) (by omega)
    rw [(at_trace hb fit (by omega : x-i-2+2 < L+3)).1,
      show i+(x-i-2+2) = x by omega] at q
    exact q
  · intro pal
    rw [y.1,pair,(Guard.pal_iff hb n).mp pal _ y.2] at odd
    omega

def binary (t : Nat) (l : W) :=
  decide (atSum l 0 = 1) &&
    (List.range (3*t+3)).all (fun i => decide (atSum l (i+1) = i%3))

theorem binary_iff {t : Nat} {l : W} : binary t l = true ↔
    atSum l 0 = 1 ∧ ∀ i, i < 3*t+3 → atSum l (i+1) = i%3 := by
  simp only [binary,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]

theorem binary_separate (t : Nat) : Separate (3*t+4) (binary t) := by
  intro l h j hj small
  simp only [hits,Bool.and_eq_true,decide_eq_true_eq,binary_iff] at h
  apply Bool.eq_false_iff.mpr
  intro other
  simp only [hits,Bool.and_eq_true,decide_eq_true_eq,binary_iff] at other
  have f := other.2.1
  have g := other.2.2 0 (by omega)
  rw [at_drop (by omega : 0 < 3*t+4),Nat.add_zero] at f
  rw [at_drop (by omega : 0+1 < 3*t+4)] at g
  have k := h.2.2 (j-1) (by omega)
  rw [Nat.sub_add_cancel hj,atSum,List.getElem?_take_of_lt small] at k
  unfold atSum at f g
  have next : j < 3*t+3 := by omega
  have q := h.2.2 j next
  rw [atSum,List.getElem?_take_of_lt (by omega)] at q
  change l[j+1]?.getD 0 = 0 at g
  omega

theorem binary_sound {t n i : Nat}
    (h : hits (3*t+4) (binary t) ((trace Binary.hb n).drop i)) (j : Nat) (le : j ≤ t) :
    orbit 2 n j ≠ rev 2 (orbit 2 n j) := by
  simp only [hits,Bool.and_eq_true,decide_eq_true_eq,binary_iff] at h
  obtain ⟨fit,_,q⟩ := h
  have v (u : Nat) (p : i+1 ≤ u) (r : u ≤ i+3*t+3) :
      Binary.Q n u = (u-(i+1))%3 := by
    have := q (u-(i+1)) (by omega)
    rw [(at_trace Binary.hb fit (by omega : u-(i+1)+1 < 3*t+4)).1,
      show i+(u-(i+1)+1) = u by omega] at this
    exact this
  have s : Binary.Strip n (i+1) (i+3*t+3) := by
    refine ⟨by have := (at_trace Binary.hb fit (j:=3*t+3) (by omega)).2; omega,?_⟩
    intro x lo hi
    rw [Binary.perm,v x lo (by omega),v (x+1) (by omega) (by omega),v (x+2) (by omega) hi]
    omega
  apply Binary.through s _ j le
  rw [Binary.debt,v (i+1) (by omega) (by omega)]
  simp
  omega

#print axioms Marker.Pattern.run_separate
#print axioms Marker.Pattern.run_sound
#print axioms Marker.Pattern.binary_separate
#print axioms Marker.Pattern.binary_sound
end Marker.Pattern
