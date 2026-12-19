import ShortSteps
import FiveDelay

/-! A logarithmic horizon for finding an obstruction on the way to A.
A positive test here refers only to the finite incoming path. -/
namespace EntranceBound
open Ordinary PowerBases PowerAncestors EvenEntrance VanLandingham SixSteps
variable {b n k t i : Nat}

theorem length_of {xs : List Nat} (hb : 1 < b) (ok : canonical b xs) :
    (Coded.digits hb (read b xs)).length = xs.length := by
  have e := congrArg List.length (encoded hb ok)
  simpa [asWord] using e

/-- For widths at least four a plateau lasts at most k additions. -/
theorem grow (hb : 1 < b) (size : b ≤ 2^k) (hn : 0 < n)
    (len : 4 ≤ (Coded.digits hb n).length) :
    (Coded.digits hb n).length < (Coded.digits hb (orbit b n (k+1))).length := by
  obtain ⟨same,pos⟩ := EndpointGrowth.standard_form hb n
  obtain ⟨p,hp⟩ := EndpointGrowth.panel_of_word _ (pos hn) (by simpa using len)
  have hv : Coded.value p.word = n := by rw [hp,Coded.value,List.reverse_reverse,same]
  obtain ⟨g,walk,e⟩ := p.walk hb (k+1)
  rw [hv,hp,List.length_reverse] at e
  rw [orbit_eq hb,e]
  by_cases zero : g=0
  · subst g
    generalize time : k+1 = t at walk
    cases walk with
    | stop gap lim =>
      have below : _ := Nat.mul_le_mul_left 2 size
      have hi := gap.time (m:=k+1) (by rw [Nat.pow_succ]; omega)
        (show 2^0 ≤ p.ends.s from p.valid.1)
      omega
  omega

theorem six_by (hb : 1 < b) (size : b ≤ 2^k) (low : b^4 ≤ n) :
    b^5 ≤ orbit b n (k+1) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) low
  obtain ⟨xs,ok,eq,_⟩ := word_of hb hn
  have l : b^4 < b^xs.length := Nat.lt_of_le_of_lt (eq ▸ low) (bound hb ok.1).1
  rw [Nat.pow_lt_pow_iff_right hb] at l
  have start : 5 ≤ (Coded.digits hb n).length := by rw [eq,length_of hb ok]; omega
  have h := grow hb size hn (by omega)
  obtain ⟨ys,valid,val,_⟩ := word_of hb (increasing hb hn (k+1)).1
  rw [val,length_of hb valid] at h
  rw [val]
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ ys.length-1)) (leading valid)

/-- The same horizon works for all widths of inputs leading to A. -/
theorem horizon (hb : 1 < b) (size : b ≤ 2^k) (hn : 0 < n)
    (hit : orbit b n t = read b (start b)) :
    clearPath b n t ↔ clearPath b n (min t (k+3)) := by
  refine ⟨fun path i hi le => path i hi (by omega),?_⟩
  intro short
  by_cases few : t ≤ k+3
  · rwa [Nat.min_eq_left few] at short
  rw [Nat.min_eq_right (by omega : k+3 ≤ t)] at short
  by_cases small : n < b^4
  · exact (ShortSteps.one_step hb small hn hit).mpr (short 1 (by decide) (by omega))
  let s := orbit b n (k+1)
  have low : b^5 ≤ s := six_by hb size (by omega)
  have pos : 0 < s := (increasing hb hn _).1
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (by omega : k+1+1 ≤ t)
  have tail : orbit b s (u+1) = read b (start b) := by
    rw [← append_at hb (rfl : orbit b n (k+1) = s),show k+1+(u+1)=t by omega,hit]
  have upper : s < b^6 := SixDigits.below hb pos u tail
  obtain ⟨ds,ok,val,_⟩ := word_of hb pos
  have high : b^(ds.length-1) < b^6 := Nat.lt_of_le_of_lt (leading ok) (val ▸ upper)
  have minlen : b^5 < b^ds.length := Nat.lt_of_le_of_lt (val ▸ low) (bound hb ok.1).1
  rw [Nat.pow_lt_pow_iff_right hb] at high minlen
  obtain ⟨a,c,e,f,g,h,rfl⟩ := split6 (by omega : ds.length = 6)
  have two : clearPath b s (min (u+1) 2) := by
    intro i hi le
    rw [← append_at hb (rfl : orbit b n (k+1) = s)]
    exact short _ (by omega) (by omega)
  have rest : clearPath b s (u+1) := by
    rw [val] at tail two ⊢
    exact (SixSteps.two_steps hb ok tail).mpr two
  rw [show t = k+1+(u+1) by omega]
  exact FiveDelay.join_clear hb (fun i hi le => short i hi (by omega)) rest

theorem first_bound (hb : 1 < b) (size : b ≤ 2^k) (hn : 0 < n)
    (hit : orbit b n t = read b (start b)) (pal : First b n i) (le : i ≤ t) :
    i ≤ k+3 := by
  apply Nat.le_of_not_gt
  intro later
  have clear := (horizon hb size hn hit).mpr
    (fun j hj bound => pal.2.2 _ hj (by omega))
  exact prefix_clear clear pal le

/-- Infinite avoidance still requires the unrestricted future of A. -/
theorem survival (hb : 1 < b) (size : b ≤ 2^k) (hn : 0 < n)
    (hit : orbit b n t = read b (start b)) :
    VanLandingham.Lychrel b n ↔
      clearPath b n (min t (k+3)) ∧ Coded.Lychrel hb (read b (start b)) := by
  rw [continue_iff hb hn hit,horizon hb size hn hit]

/-- This lower family and first_bound give logarithmic worst-case delay. -/
theorem lower_family (k : Nat) :
    ∃ b, 2^(3*k+3) < b ∧ b < 2^(3*k+4) ∧
      ∀ t, 0 < t → t ≤ 2*k+2 →
        ∃ n, b^4 ≤ n ∧ n < b^5 ∧ n ≠ rev b n ∧
          First b n t ∧ orbit b n (t+2*k+4) = read b (start b) := by
  let h := 2^k
  let b := FiveDelay.radix h
  have pos : 0 < h := Nat.two_pow_pos k
  obtain ⟨hb,u,v,eq⟩ := FiveDelay.scale pos (rfl : b = FiveDelay.radix h)
  have cube : 2^(3*k) = h^3 := by rw [Nat.mul_comm 3 k,Nat.pow_mul]
  rw [Nat.pow_add,Nat.pow_add 2 (3*k) 4,cube]
  refine ⟨b,by omega,by omega,?_⟩
  intro t ht lt
  exact FiveDelay.all_times (rfl : h = 2^k) rfl ht lt

#print axioms EntranceBound.grow
#print axioms EntranceBound.six_by
#print axioms EntranceBound.horizon
#print axioms EntranceBound.first_bound
#print axioms EntranceBound.survival
#print axioms EntranceBound.lower_family

end EntranceBound
