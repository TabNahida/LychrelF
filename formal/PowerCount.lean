import PowerAncestors

/-!
Enumerate the exact backward orbit of A_1 in an even base.
Each reflected digit pair of a given sum has one free coordinate.
The enumeration has no duplicates, including across different depths.
-/
namespace PowerCount
open Ordinary PowerBases PowerAncestors

variable {b n m t q j : Nat}

def block (m : Nat) (f : Nat → List Nat) := (List.range m).flatMap f

theorem mem_block {f : Nat → List Nat} :
    n ∈ block m f ↔ ∃ k, k < m ∧ n ∈ f k := by simp [block]

theorem length_block {f : Nat → List Nat} (h : ∀ k, (f k).length = n) :
    (block m f).length = m*n := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
    rw [block,List.range_succ,List.flatMap_append,List.length_append]
    unfold block at ih
    simp [ih,h,Nat.succ_mul]

theorem nodup_block {f : Nat → List Nat} (each : ∀ i, i < m → (f i).Nodup)
    (key : ∀ i, i < m → ∀ j, j < m → ∀ n, n ∈ f i → n ∈ f j → i = j) :
    (block m f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i hi => each i (List.mem_range.mp hi),?_⟩
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j hi hj ne x hx y hy eq
  subst y
  exact ne (key i (List.mem_range.mp hi) j (List.mem_range.mp hj) x hx hy)

def fiveDigits (b t i j : Nat) := five b (i+1) (b-t+j) (b-1-j) (t-2-i)
def sixDigits (b i j k : Nat) := [i+1,j,k,b-2-k,b-1-j,b-1-i]

def fives (b t : Nat) := block (t-1) fun i =>
  block t fun j => [read b (fiveDigits b t i j)]

def sixes (b : Nat) := block (b-1) fun i =>
  block b fun j => block (b-1) fun k => [read b (sixDigits b i j k)]

theorem five_length (b t : Nat) : (fives b t).length = (t-1)*t := by
  unfold fives
  apply length_block
  intro i
  simpa only [Nat.mul_one] using length_block (m:=t) (n:=1)
    (f:=fun j => [read b (fiveDigits b t i j)]) (fun _ => rfl)

theorem six_length (b : Nat) : (sixes b).length = b*(b-1)^2 := by
  rw [show b*(b-1)^2 = (b-1)*(b*(b-1)) by grind]
  unfold sixes
  apply length_block
  intro i
  apply length_block
  intro j
  simpa only [Nat.mul_one] using length_block (m:=b-1) (n:=1)
    (f:=fun k => [read b (sixDigits b i j k)]) (fun _ => rfl)

theorem five_valid (ht : t ≤ b) {i j : Nat} (hi : i < t-1) (hj : j < t) :
    canonical b (fiveDigits b t i j) := by
  simp [fiveDigits,five,canonical,allowed]; omega

theorem six_valid {i j k : Nat} (hi : i < b-1) (hj : j < b) (hk : k < b-1) :
    canonical b (sixDigits b i j k) := by
  simp [sixDigits,canonical,allowed]; omega

theorem five_unique (hb : 1 < b) (ht : t ≤ b) : (fives b t).Nodup := by
  unfold fives
  apply nodup_block
  · intro i hi
    apply nodup_block (by simp)
    intro j hj v hv n h h'
    simp only [List.mem_singleton] at h h'
    have eq := same_word hb (five_valid ht hi hj) (five_valid ht hi hv) (h.symm.trans h')
    simp [fiveDigits,five] at eq
    omega
  intro i hi u hu n h h'
  obtain ⟨j,hj,h⟩ := mem_block.mp h
  obtain ⟨v,hv,h'⟩ := mem_block.mp h'
  simp only [List.mem_singleton] at h h'
  have eq := same_word hb (five_valid ht hi hj) (five_valid ht hu hv) (h.symm.trans h')
  simp [fiveDigits,five] at eq
  omega

theorem six_unique (hb : 1 < b) : (sixes b).Nodup := by
  unfold sixes
  apply nodup_block
  · intro i hi
    apply nodup_block
    · intro j hj
      apply nodup_block (by simp)
      intro k hk w hw n h h'
      simp only [List.mem_singleton] at h h'
      have eq := same_word hb (six_valid hi hj hk) (six_valid hi hj hw) (h.symm.trans h')
      simp [sixDigits] at eq
      omega
    intro j hj v hv n h h'
    obtain ⟨k,hk,h⟩ := mem_block.mp h
    obtain ⟨w,hw,h'⟩ := mem_block.mp h'
    simp only [List.mem_singleton] at h h'
    have eq := same_word hb (six_valid hi hj hk) (six_valid hi hv hw) (h.symm.trans h')
    simp [sixDigits] at eq
    omega
  intro i hi u hu n h h'
  obtain ⟨j,hj,h⟩ := mem_block.mp h
  obtain ⟨v,hv,h'⟩ := mem_block.mp h'
  obtain ⟨k,hk,h⟩ := mem_block.mp h
  obtain ⟨w,hw,h'⟩ := mem_block.mp h'
  simp only [List.mem_singleton] at h h'
  have eq := same_word hb (six_valid hi hj hk) (six_valid hu hv hw) (h.symm.trans h')
  simp [sixDigits] at eq
  omega

theorem mem_sixes : n ∈ sixes b ↔ layer b 1 n := by
  simp only [sixes,mem_block,List.mem_singleton]
  constructor
  · rintro ⟨i,hi,j,hj,k,hk,rfl⟩
    exact ⟨_,_,_,_,_,_,six_valid hi hj hk,rfl,by omega,by omega,by omega⟩
  · rintro ⟨u,v,w,x,y,z,ok,rfl,s0,s1,s2⟩
    simp [canonical,allowed] at ok
    refine ⟨u-1,by omega,v,by omega,w,by omega,?_⟩
    apply congrArg (PowerBases.read b)
    simp [sixDigits]; omega

theorem mem_fives (size : b = t*2^j) :
    n ∈ fives b t ↔ layer b (j+2) n := by
  have ht : t ≤ b := by rw [size]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
  simp only [fives,mem_block,List.mem_singleton]
  constructor
  · rintro ⟨i,hi,k,hk,rfl⟩
    exact ⟨t,_,_,_,_,size,five_valid ht hi hk,rfl,by omega,by omega⟩
  · rintro ⟨q,u,v,w,z,scale,ok,rfl,s0,s1⟩
    have eq := Nat.mul_right_cancel (Nat.two_pow_pos j) (scale.symm.trans size)
    subst q
    simp [canonical,allowed,five] at ok
    refine ⟨u-1,by omega,v-(b-t),by omega,?_⟩
    apply congrArg (PowerBases.read b)
    simp [fiveDigits,five]; omega

theorem unique_depth (hb : 1 < b) (h : layer b m n) (k : layer b j n) : m = j := by
  have hn := positive hb h
  have eq := (reaches hb h).trans (reaches hb k).symm
  have strict (u v : Nat) (lt : u < v) : orbit b n u < orbit b n v := by
    induction v with
    | zero => omega
    | succ v ih =>
      have grows := (increasing hb hn v).2
      by_cases same : u = v
      · rw [same]; exact grows
      exact Nat.lt_trans (ih (by omega)) grows
  rcases Nat.lt_trichotomy m j with left|e|right
  · have := strict _ _ left; omega
  · exact e
  · have := strict _ _ right; omega


/-- Pulling a factor of two from the odd part is impossible. -/
theorem factor (odd : q%2 = 1) (eq : q*2^m = t*2^j) :
    j ≤ m ∧ t = q*2^(m-j) := by
  have le : j ≤ m := by
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ j by omega)
    have h : q*2^m = (t*2^k*2)*2^m := by
      rw [eq,hk,Nat.pow_add,Nat.pow_succ]
      ac_rfl
    have := Nat.mul_right_cancel (Nat.two_pow_pos m) h
    omega
  refine ⟨le,?_⟩
  apply Nat.mul_right_cancel (Nat.two_pow_pos j)
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel le,eq]

theorem scale (size : b = q*2^m) {i : Nat} (hi : i ≤ m) :
    b = q*2^i*2^(m-i) := by
  rw [Nat.mul_assoc,← Nat.pow_add,show i+(m-i) = m by omega,size]

def firstFive (b q k : Nat) := block k fun i => fives b (q*2^i)

theorem first_unique (hb : 1 < b) (size : b = q*2^m) : (firstFive b q (m+1)).Nodup := by
  apply nodup_block
  · intro i hi
    apply five_unique hb
    rw [size]
    exact Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by decide) (by omega))
  intro i hi j hj n h k
  have eq := unique_depth hb ((mem_fives (scale size (by omega : i ≤ m))).mp h)
    ((mem_fives (scale size (by omega : j ≤ m))).mp k)
  omega

theorem first_length (b k : Nat) (hq : 0 < q) :
    3*(firstFive b q k).length + q^2 + 3*(q*2^k) = (q*2^k)^2 + 3*q := by
  induction k with
  | zero => simp [firstFive,block]
  | succ k ih =>
    have step : firstFive b q (k+1) = firstFive b q k ++ fives b (q*2^k) := by
      simp [firstFive,block,List.range_succ]
    rw [step,List.length_append,five_length,Nat.pow_succ]
    have eq := Nat.sub_add_cancel (show 1 ≤ q*2^k from Nat.mul_pos hq (Nat.two_pow_pos _))
    grind

theorem first_mem (size : b = q*2^m) (odd : q%2 = 1) :
    n ∈ firstFive b q (m+1) ↔ ∃ j, layer b (j+2) n := by
  rw [firstFive,mem_block]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨m-i,(mem_fives (scale size (by omega : i ≤ m))).mp h⟩
  · rintro ⟨j,h⟩
    have lim : j ≤ m := by
      obtain ⟨_,_,_,_,_,eq,_⟩ := h
      exact (factor odd (size.symm.trans eq)).1
    have fact := scale size (by omega : m-j ≤ m)
    rw [show m-(m-j) = j by omega] at fact
    exact ⟨m-j,by omega,(mem_fives fact).mpr h⟩

/-- List in order of length seven, length six and finally length five
with the parameter increasing. No numerical ordering is needed. -/
def allInputs (b q m : Nat) := [read b (start b)] ++ sixes b ++ firstFive b q (m+1)

theorem all_unique (hb : 1 < b) (size : b = q*2^m) (odd : q%2 = 1) :
    (allInputs b q m).Nodup := by
  rw [allInputs,List.nodup_append,List.nodup_append]
  refine ⟨⟨by simp,six_unique hb,?_⟩,first_unique hb size,?_⟩
  · intro x hx y hy eq
    subst y
    have h : layer b 0 x := List.mem_singleton.mp hx
    have := unique_depth hb h (mem_sixes.mp hy)
    omega
  · intro x hx y hy eq
    subst y
    obtain ⟨j,h⟩ := (first_mem size odd).mp hy
    rcases List.mem_append.mp hx with a | a
    · have k : layer b 0 x := List.mem_singleton.mp a
      have := unique_depth hb k h
      omega
    · have := unique_depth hb (mem_sixes.mp a) h
      omega

theorem all_mem (size : b = q*2^m) (odd : q%2 = 1) :
    n ∈ allInputs b q m ↔ ∃ t, layer b t n := by
  rw [allInputs,List.mem_append,List.mem_append,List.mem_singleton,mem_sixes,first_mem size odd]
  constructor
  · rintro ((h|h)|⟨j,h⟩)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨j+2,h⟩
  · rintro ⟨t,h⟩
    match t with
    | 0 => exact .inl (.inl h)
    | 1 => exact .inl (.inr h)
    | j+2 => exact .inr ⟨j,h⟩

theorem all_length (hb : 1 < b) (size : b = q*2^m) (odd : q%2 = 1) :
    3*(allInputs b q m).length + 2*b^2 + 3*b + q^2 = 3*b^3 + 3 + 3*q := by
  have eq := first_length b (m+1) (by omega : 0 < q)
  have fact : q*2^(m+1) = b*2 := by rw [size,Nat.pow_succ 2 m,Nat.mul_assoc]
  rw [fact] at eq
  have diff := Nat.sub_add_cancel (show 1 ≤ b by omega)
  rw [allInputs,List.length_append,List.length_append,six_length,List.length_singleton]
  grind

theorem even_count (hb : 1 < b) (even : b%2 = 0) (size : b = q*2^m) (odd : q%2 = 1) :
    let l := allInputs b q m
    let goal := read b [1,0,b-1,b-2,b-1,0,0]
    l.Nodup ∧ 3*l.length + 2*b^2 + 3*b + q^2 = 3*b^3 + 3 + 3*q ∧
    (∀ n, n ∈ l ↔ 0 < n ∧ ∃ t, orbit b n t = goal) ∧
    (seed b ∈ l ∧ ∀ n, n ∈ l → seed b ≤ n) := by
  have eq : read b [1,0,b-1,b-2,b-1,0,0] = (a b).num b 0 := start_value b
  refine ⟨all_unique hb size odd,all_length hb size odd,?_,?_,?_⟩
  · intro n
    rw [all_mem size odd]
    constructor
    · rintro ⟨t,h⟩
      exact ⟨positive hb h,t,(reaches hb h).trans eq.symm⟩
    · rintro ⟨hn,t,hit⟩
      exact ⟨t,(even_ancestors hb even hn t).mp (hit.trans eq)⟩
  · have good : canonical b (five b 1 0 (b-1) (b-2)) := by simp [five,canonical,allowed]; omega
    have pos : 0 < seed b := by
      rw [seed_value hb]
      exact Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (leading good)
    exact (all_mem size odd).mpr ⟨2,(even_ancestors hb even pos 2).mp (entrance hb)⟩
  · intro n hn
    obtain ⟨_,h⟩ := (all_mem size odd).mp hn
    exact lower hb h

/-- An explicit duplicate-free list of *all* positive integers that
ever visit the seven-digit entrance, with a closed formula for its size. -/
theorem exact_count (r : Nat) :
    let b := 2^(r+1)
    let l := allInputs b 1 (r+1)
    let goal := read b [1,0,b-1,b-2,b-1,0,0]
    l.Nodup ∧ 3*l.length + 2*b^2 + 3*b = 3*b^3 + 5 ∧
    (∀ n, n ∈ l ↔ 0 < n ∧ ∃ t, orbit b n t = goal) ∧
    ∀ n, n ∈ l → ∀ t, orbit b n t ≠ rev b (orbit b n t) := by
  let b := 2^(r+1)
  have power : b = 2^(r+1) := rfl
  have hb : 1 < b := by rw [power,Nat.pow_succ]; have := Nat.two_pow_pos r; omega
  have size : b = 1*2^(r+1) := by simp [b]
  obtain ⟨unique,len,mem,_⟩ := even_count hb (by rw [power,Nat.pow_succ]; omega) size (by decide)
  refine ⟨unique,by unfold b at len; omega,mem,?_⟩
  intro n h
  obtain ⟨_,k⟩ := (all_mem size (by decide)).mp h
  exact ((equivalence hb _).mp (safe hb power k)).2

#print axioms PowerCount.five_length
#print axioms PowerCount.six_length
#print axioms PowerCount.first_length
#print axioms PowerCount.all_unique
#print axioms PowerCount.all_mem
#print axioms PowerCount.all_length
#print axioms PowerCount.even_count
#print axioms PowerCount.exact_count

end PowerCount
