import PositiveSteps

/-!
For 2^m < b < 2^(m+1), no palindrome can occur up to step m+2
from the target [1,0,b-1,b-2,b-1,0,0]. Characterize equality in
the bound m+3 and transfer the first time to all even-base ancestors.
-/
namespace Earliest
open Ordinary PowerBases PowerAncestors EvenEntrance VanLandingham

variable {b u t m n j h y : Nat}

def target (b : Nat) := read b (start b)
def ramp (b t : Nat) := [t,t,b-t,b-1-2*t,b-1-t,t-1,t]
def shoulder (b u : Nat) := [u,u,b-u-1,2*b-2*u-1,b-u-1,u-1,u]

theorem mirror {ds : List Nat} (hb : 1 < b) (ok : canonical b ds)
    (pal : read b ds = rev b (read b ds)) : ds = ds.reverse := by
  have eq := (palindrome hb _).mp pal
  have val := encoded hb ok
  rw [val] at eq
  rw [eq] at val
  have same := congrArg (List.map Fin.val) val
  rw [List.map_reverse,decode_word hb ok.1] at same
  exact same.symm

local macro "sum_digits" : tactic =>
  `(tactic| (simp [PowerBases.read]
             apply Int.ofNat_inj.mp
             simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
             grind))

theorem ramp_ok (pos : 0 < t) (lt : 2*t < b) : canonical b (ramp b t) := by
  simp [ramp,canonical,allowed]; omega

theorem doubling (lt : 2*2^j < b) :
    orbit b (target b) (j+1) = read b (ramp b (2^j)) := by
  induction j with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at lt ⊢
    have ok : canonical b (start b) := by simp [canonical,start,allowed]; omega
    rw [orbit,orbit,target,reverse (by omega) ok]
    unfold start ramp
    sum_digits
  | succ j ih =>
    rw [Nat.pow_succ] at lt ⊢
    have pos := Nat.two_pow_pos j
    rw [orbit,ih (by omega),reverse (by omega) (ramp_ok pos (by omega))]
    unfold ramp
    sum_digits

theorem low_clear (small : 2^m < b) (le : j ≤ m) :
    orbit b (target b) j ≠ rev b (orbit b (target b) j) := by
  cases j with
  | zero =>
    have := Nat.two_pow_pos m
    exact target_diff (by omega)
  | succ j =>
    have size := Nat.pow_le_pow_right (by decide : 0 < 2) le
    rw [Nat.pow_succ] at size
    have pos := Nat.two_pow_pos j
    rw [doubling (by omega)]
    intro pal
    have bad := mirror (by omega) (ramp_ok pos (by omega)) pal
    simp [ramp] at bad
    omega

theorem top (power : u = 2^m) (lo : u < b) (hi : b < 2*u) :
    orbit b (target b) (m+1) = read b (shoulder b u) := by
  cases m with
  | zero => simp at power; omega
  | succ j =>
    rw [Nat.pow_succ] at power
    have pos := Nat.two_pow_pos j
    rw [orbit,doubling (by omega),reverse (by omega) (ramp_ok pos (by omega)),power]
    unfold ramp shoulder
    sum_digits

def leftWord (h y : Nat) := [1,h+1,h-1,y-1,2*y,y,h,h]
def rightWord (b h y : Nat) := [1,h+1,h-1,y,2*y-b,y,h,h]

def center (b h y : Nat) :=
  if 2*y < b then leftWord h y else rightWord b h y

theorem shoulder_ok (lo : u < b) (hi : b < 2*u) :
    canonical b (shoulder b u) := by
  simp [shoulder,canonical,allowed]; omega

theorem middle (power : u = 2^m) (lo : u < b) (hi : b < 2*u)
    (outer : h = 2*u-b) (inner : y = 2*b-2*u-1) :
    orbit b (target b) (m+2) = read b (center b h y) := by
  rw [orbit,top power lo hi,reverse (by omega) (shoulder_ok lo hi)]
  unfold center
  split
  · rw [outer,inner]
    unfold shoulder leftWord
    sum_digits
  · rw [outer,inner]
    unfold shoulder rightWord
    sum_digits

theorem before (power : u = 2^m) (lo : u < b) (hi : b < 2*u) (le : j < m+3) :
    orbit b (target b) j ≠ rev b (orbit b (target b) j) := by
  have hb : 1 < b := by omega
  by_cases earlier : j ≤ m
  · exact low_clear (by omega : 2^m < b) earlier
  by_cases atTop : j = m+1
  · rw [atTop,top power lo hi]
    intro pal
    have bad := mirror hb (shoulder_ok lo hi) pal
    simp [shoulder] at bad
    omega
  rw [show j = m+2 by omega,middle power lo hi rfl rfl]
  unfold center
  split
  · intro pal
    have ok : canonical b (leftWord (2*u-b) (2*b-2*u-1)) := by
      simp [leftWord,canonical,allowed]; omega
    have bad := mirror hb ok pal
    simp [leftWord] at bad
  · intro pal
    have ok : canonical b (rightWord b (2*u-b) (2*b-2*u-1)) := by
      simp [rightWord,canonical,allowed]; omega
    have bad := mirror hb ok pal
    simp [rightWord] at bad

/-- Without a central carry, the second pair overflows. The case y=1
also overflows at the most significant position. -/
theorem left_miss (hp : 0 < h) (yp : 0 < y) (size : b = h+y+1)
    (small : 2*y < b) :
    let x := read b (leftWord h y)
    x + rev b x ≠ rev b (x + rev b x) := by
  have hb : 1 < b := by omega
  have ok : canonical b (leftWord h y) := by simp [leftWord,canonical,allowed]; omega
  dsimp only
  rw [reverse hb ok]
  by_cases cap : y = 1
  · let out := [1,0,h-y,b-2,2,2,b-1,h-y,h+1]
    have valid : canonical b out := by simp [out,canonical,allowed]; omega
    have eq : read b (leftWord h y) + read b (leftWord h y).reverse = read b out := by
      unfold leftWord out
      rw [cap]
      sum_digits
    rw [eq]
    intro pal
    have bad := mirror hb valid pal
    simp [out] at bad
    omega
  by_cases mid : 3*y-1 < b
  · let out := [h+2,h-y,b-2,3*y-1,3*y-1,b-1,h-y,h+1]
    have valid : canonical b out := by simp [out,canonical,allowed]; omega
    have eq : read b (leftWord h y) + read b (leftWord h y).reverse = read b out := by
      unfold leftWord out
      rw [show y = b-h-1 by omega]
      sum_digits
    rw [eq]
    intro pal
    have bad := mirror hb valid pal
    simp [out] at bad
  · let out := [h+2,h-y,b-1,3*y-b,3*y-1-b,b-1,h-y,h+1]
    have valid : canonical b out := by simp [out,canonical,allowed]; omega
    have eq : read b (leftWord h y) + read b (leftWord h y).reverse = read b out := by
      unfold leftWord out
      rw [show y = b-h-1 by omega]
      sum_digits
    rw [eq]
    intro pal
    have bad := mirror hb valid pal
    simp [out] at bad

def result (b h y : Nat) :=
  [h+1,2*h+1,b-2,3*y-b,3*y-b,b-2,2*h+1,h+1]

theorem right_hit (hp : 0 < h) (yp : 0 < y) (size : b = h+y+1)
    (big : b ≤ 2*y) (mid : 3*y < 2*b) :
    let x := read b (rightWord b h y)
    x + rev b x = read b (result b h y) ∧
      read b (result b h y) = rev b (read b (result b h y)) := by
  have hb : 1 < b := by omega
  have ok : canonical b (rightWord b h y) := by simp [rightWord,canonical,allowed]; omega
  have valid : canonical b (result b h y) := by simp [result,canonical,allowed]; omega
  dsimp only
  constructor
  · rw [reverse hb ok]
    unfold rightWord result
    rw [show y = b-h-1 by omega]
    sum_digits
  · rw [reverse hb valid]
    rfl

theorem right_miss (hp : 0 < h) (yp : 0 < y) (size : b = h+y+1)
    (big : b ≤ 2*y) (mid : 2*b ≤ 3*y) :
    let x := read b (rightWord b h y)
    x + rev b x ≠ rev b (x + rev b x) := by
  have hb : 1 < b := by omega
  have ok : canonical b (rightWord b h y) := by simp [rightWord,canonical,allowed]; omega
  let out := [h+1,2*h+1,b-1,3*y+1-2*b,3*y-2*b,b-2,2*h+1,h+1]
  have valid : canonical b out := by simp [out,canonical,allowed]; omega
  have eq : read b (rightWord b h y) + rev b (read b (rightWord b h y)) = read b out := by
    rw [reverse hb ok]
    unfold rightWord out
    rw [show y = b-h-1 by omega]
    sum_digits
  dsimp only
  rw [eq]
  intro pal
  have bad := mirror hb valid pal
  simp [out] at bad
  omega

/-- The upper inequality is rounded using the fact that u is even. -/
theorem even_scale (power : u = 2^m) (lo : u < b) (hi : b < 2*u) : ∃ t, u = 2*t := by
  cases m with
  | zero => simp at power; omega
  | succ j => exact ⟨2^j,by rw [power,Nat.pow_succ,Nat.mul_comm]⟩

theorem hit_value (power : u = 2^m) (lo : u < b) (hi : b < 2*u)
    (band : 4*u+2 ≤ 3*b ∧ 2*b ≤ 3*u) :
    orbit b (target b) (m+3) = read b (result b (2*u-b) (2*b-2*u-1)) ∧
    orbit b (target b) (m+3) = rev b (orbit b (target b) (m+3)) := by
  have ok := right_hit (b:=b) (h:=2*u-b) (y:=2*b-2*u-1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [orbit,middle power lo hi rfl rfl,center,ite_eq_right (by omega)]
  exact ⟨ok.1,by rw [ok.1]; exact ok.2⟩

/-- An exact interval of bases. The time is counted from the target. -/
theorem sharp_iff (power : u = 2^m) (lo : u < b) (hi : b < 2*u) :
    First b (target b) (m+3) ↔ 4*u+2 ≤ 3*b ∧ 2*b ≤ 3*u := by
  constructor
  · intro first
    have pal := first.2.1
    rw [orbit,middle power lo hi rfl rfl,center] at pal
    obtain ⟨z,even⟩ := even_scale power lo hi
    split at pal
    · exact False.elim (left_miss (b:=b) (h:=2*u-b) (y:=2*b-2*u-1)
        (by omega) (by omega) (by omega) (by omega) pal)
    · by_cases hit : 2*b ≤ 3*u
      · omega
      exact False.elim (right_miss (b:=b) (h:=2*u-b) (y:=2*b-2*u-1)
        (by omega) (by omega) (by omega) (by omega) (by omega) pal)
  · intro band
    exact ⟨by omega,(hit_value power lo hi band).2,fun i _ lt => before power lo hi lt⟩

/-- For every ancestor in an even base the same sharp offset applies.
A palindromic starting integer is allowed by First. -/
theorem even_first_iff (power : u = 2^m) (lo : u < b) (hi : b < 2*u)
    (even : b % 2 = 0) (pos : 0 < n) (meet : orbit b n t = target b) :
    First b n (t+(m+3)) ↔ 4*u+2 ≤ 3*b ∧ 2*b ≤ 3*u := by
  have hb : 1 < b := by omega
  rw [← sharp_iff power lo hi]
  constructor
  · rintro ⟨_,pal,_⟩
    rw [append_at hb meet] at pal
    exact ⟨by omega,pal,fun i _ lt => before power lo hi lt⟩
  · exact first_after hb even pos meet

/-- Any earlier palindrome in a possibly odd base must be strictly
before arrival. Every ancestor meets a palindrome in the band. -/
theorem all_hit (power : u = 2^m) (lo : u < b) (hi : b < 2*u)
    (band : 4*u+2 ≤ 3*b ∧ 2*b ≤ 3*u) (meet : visitsA b n) :
    ¬ VanLandingham.Lychrel b n := by
  obtain ⟨_,t,hit⟩ := meet
  intro good
  have hb : 1 < b := by omega
  apply good.2 (t+(m+3)) (by omega)
  rw [append_at hb hit]
  exact (hit_value power lo hi band).2


/-- In an arbitrary base, the only extra requirement is clearance up to A. -/
theorem arrival_iff (power : u = 2^m) (lo : u < b) (hi : b < 2*u)
    (meet : orbit b n t = target b) :
    First b n (t+(m+3)) ↔
      (∀ j, 0 < j → j ≤ t → orbit b n j ≠ rev b (orbit b n j)) ∧
      4*u+2 ≤ 3*b ∧ 2*b ≤ 3*u := by
  have hb : 1 < b := by omega
  rw [← sharp_iff power lo hi]
  constructor
  · rintro ⟨_,pal,early⟩
    rw [append_at hb meet] at pal
    exact ⟨fun j hj le => early _ hj (by omega),
      by omega,pal,fun i _ lt => before power lo hi lt⟩
  · rintro ⟨path,_,hit,_⟩
    refine ⟨by omega,by rw [append_at hb meet]; exact hit,?_⟩
    intro i pos lt
    by_cases short : i ≤ t
    · exact path _ pos short
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t ≤ i)
    rw [append_at hb meet]
    exact before power lo hi (by omega)

def interval (u : Nat) :=
  (List.range ((u+2)/6)).map fun j => (4*u+1)/3+1+j

theorem interval_iff (power : u = 2^m) :
    b ∈ interval u ↔ u < b ∧ b < 2*u ∧ First b (target b) (m+3) := by
  have parity : u = 1 ∨ ∃ t, u = 2*t := by
    cases m with
    | zero => left; exact power
    | succ j => exact Or.inr ⟨2^j,by rw [power,Nat.pow_succ,Nat.mul_comm]⟩
  simp only [interval,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,small,eq⟩
    have lo : u < b := by omega
    have hi : b < 2*u := by omega
    exact ⟨lo,hi,(sharp_iff power lo hi).mpr (by omega)⟩
  · rintro ⟨lo,hi,first⟩
    have band := (sharp_iff power lo hi).mp first
    exact ⟨b-((4*u+1)/3+1),by omega,by omega⟩

def bases (n : Nat) := PowerCount.block n fun i => interval (2^i)

theorem bases_iff : b ∈ bases n ↔ b ≤ 2^n ∧
    ∃ m, 2^m < b ∧ b < 2*2^m ∧ First b (target b) (m+3) := by
  rw [bases,PowerCount.mem_block]
  constructor
  · rintro ⟨m,lt,mem⟩
    have step := (interval_iff (m:=m) rfl).mp mem
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ n from lt)
    rw [Nat.pow_succ] at le
    exact ⟨by omega,m,step⟩
  · rintro ⟨le,m,step⟩
    refine ⟨m,?_,(interval_iff rfl).mpr step⟩
    apply Classical.byContradiction
    intro ge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ m by omega)
    omega

theorem no_duplicates (n : Nat) : (bases n).Nodup := by
  apply PowerCount.nodup_block
  · intro i _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro a c _ _ ne eq
    exact ne (by omega)
  · intro i _ j _ v hi hj
    have a := (interval_iff (m:=i) rfl).mp hi
    have c := (interval_iff (m:=j) rfl).mp hj
    have only (k l : Nat) (lo : 2^k < v) (cap : v < 2*2^l) : k ≤ l := by
      apply Classical.byContradiction
      intro bad
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show l+1 ≤ k by omega)
      rw [Nat.pow_succ] at le
      omega
    exact Nat.le_antisymm (only _ _ a.1 c.2.1) (only _ _ c.1 a.2.1)

theorem exact_count (n : Nat) : (bases n).length = 2^n/6 := by
  unfold bases PowerCount.block
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,interval,List.length_map,
      List.length_range,Nat.pow_succ]
    cases n with
    | zero => decide
    | succ n =>
      rw [Nat.pow_succ]
      have parts : 2^n%3 = 0 ∨ 2^n%3 = 1 ∨ 2^n%3 = 2 := by omega
      rcases parts with eq|eq|eq <;> omega

#print axioms Earliest.before
#print axioms Earliest.hit_value
#print axioms Earliest.sharp_iff
#print axioms Earliest.even_first_iff
#print axioms Earliest.all_hit
#print axioms Earliest.arrival_iff
#print axioms Earliest.interval_iff
#print axioms Earliest.bases_iff
#print axioms Earliest.no_duplicates
#print axioms Earliest.exact_count

end Earliest
