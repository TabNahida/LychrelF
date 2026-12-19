import Ordinary

/-!
Certified counts of disjoint ordinary trajectories at a given width.
Letters 0, 1, 2 add respectively 1, a+1, c+1 pairs of digits.
-/

namespace OrbitCounts
open Coded Ordinary
variable {a c b n : Nat}

def wt (a c : Nat) (s : Letter) : Nat :=
  if s = 0 then 1 else if s = 1 then a+1 else c+1

def weight (a c : Nat) : Code → Nat
  | [] => 0
  | s :: w => wt a c s + weight a c w

def codes (a c : Nat) : Nat → List Code
  | 0 => [[]]
  | n+1 =>
    (codes a c n).map (0 :: ·) ++
    (if a ≤ n then (codes a c (n-a)).map (1 :: ·) else []) ++
    (if c ≤ n then (codes a c (n-c)).map (2 :: ·) else [])
termination_by n => n
decreasing_by all_goals omega

def count (a c n : Nat) := (codes a c n).length

theorem count_zero (a c : Nat) : count a c 0 = 1 := by simp [count,codes]

theorem count_step (a c n : Nat) : count a c (n+1) = count a c n +
    (if a ≤ n then count a c (n-a) else 0) +
    (if c ≤ n then count a c (n-c) else 0) := by
  unfold count
  rw [codes]
  split <;> split <;> simp [Nat.add_assoc]

theorem weighted {w : Code} (mem : w ∈ codes a c n) : weight a c w = n := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases n with
    | zero => simp [codes] at mem; simp [mem,weight]
    | succ n =>
      rw [codes] at mem
      rcases List.mem_append.mp mem with ha | hc
      · rcases List.mem_append.mp ha with hz | ha
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
          rw [weight, ih _ (by omega) hu]
          simp [wt,Nat.add_comm]
        · split at ha
          · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
            rw [weight, ih _ (by omega) hu, show wt a c 1 = a+1 by simp [wt]]
            omega
          · simp at ha
      · split at hc
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
          rw [weight, ih _ (by omega) hu, show wt a c 2 = c+1 by simp [wt]]
          omega
        · simp at hc

theorem prepend {xs : List Code} (letter : Letter) (h : xs.Nodup) :
    (xs.map (letter :: ·)).Nodup :=
  List.Pairwise.map _ (fun _ _ ne eq => ne (List.cons.inj eq).2) h

theorem separate {x y : Code} {s t : Letter} {xs ys : List Code} (diff : s ≠ t)
    (hx : x ∈ xs.map (s :: ·)) (hy : y ∈ ys.map (t :: ·)) : x ≠ y := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact fun h => diff (List.cons.inj h).1

theorem unique (a c n : Nat) : (codes a c n).Nodup := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [codes]
    | succ n =>
      rw [codes, List.nodup_append, List.nodup_append]
      refine ⟨⟨prepend _ (ih _ (by omega)),?_,?_⟩,?_,?_⟩
      · split
        · exact prepend _ (ih _ (by omega))
        · simp
      · intro x hx y hy
        split at hy
        · exact separate (by decide) hx hy
        · simp at hy
      · split
        · exact prepend _ (ih _ (by omega))
        · simp
      · intro x hx y hy
        split at hy
        · rcases List.mem_append.mp hx with h | h
          · exact separate (by decide) h hy
          · split at h
            · exact separate (by decide) h hy
            · simp at h
        · simp at hy

theorem weight_pad (a c k : Nat) (w : Code) :
    weight a c (pad k w) = k + weight a c w := by
  induction k with
  | zero => simp [pad]
  | succ k ih =>
    rw [show pad (k+1) w = 0 :: pad k w by simp [pad,List.replicate_succ], weight, ih,
        show wt a c 0 = 1 by rfl]
    omega

variable {p : Nat} [NeZero p]

/-- Equal starting weight forces the same amount of padding on alignment.
There is no restriction on the number of initial zero letters. -/
theorem equal_weight (hb : 1 < b) (phase : Fin p → Phase b) (next : Fin p → Fin p)
    (ok : ∀ i, Valid (phase i) (phase (next i))) (dist : Distinct phase next)
    {s j d : Nat} {tag : Letter → Nat} (rd : ReadOK (phase 0) j d tag)
    (ret : ∀ w, iterate hb (value ((phase 0).word w)) p = value ((phase 0).word (pad s w)))
    {x y : Code} (same : weight a c x = weight a c y)
    (merge : Merge hb (value ((phase 0).word x)) (value ((phase 0).word y))) :
    x = y := by
  let f := fun w => value ((phase 0).word w)
  obtain ⟨u,v,t,ht,eq⟩ := align (f:=f) (g:=f) (p:=p) (s:=s)
    (x:=x) (y:=y) (k:=0) (l:=0) (Nat.pos_of_ne_zero (NeZero.ne p)) ret ret merge
  have tz : t = 0 := by
    let i : Fin p := ⟨t, ht⟩
    have idx : (afterSteps phase next t 0 (pad (s*v+0) y)).1 = i :=
      (first_index ..).trans (dist i).2.1
    unfold f at eq
    rw [trajectory hb phase next ok, idx] at eq
    exact (dist i).2.2 (necessary hb (ok 0) (ok i) (dist 0).1 (dist i).1 eq)
  rw [tz, iterate] at eq
  have words := word_injective hb (ok 0) rd eq
  have lengths := congrArg (weight a c) words
  rw [weight_pad, weight_pad, same] at lengths
  have k := Nat.add_right_cancel lengths
  rw [k] at words
  exact List.append_cancel_left words

def start (row : Phase b) (w : Code) := value (row.word w)

theorem seed_width (hb : 1 < b) {row next : Phase b} (good : Valid row next)
    (cost : ∀ s, (row.left s).length = wt a c s) (w : Code) :
    width b (start row w) = 2*row.ends.l.length + row.core.length + 2*weight a c w := by
  have size : (row.encode w).length = weight a c w := by
    induction w with
    | nil => rfl
    | cons u w ih =>
      rw [Phase.encode, List.flatMap_cons, List.length_append, cost, weight, ← ih]
      rfl
  have first : 0 < lead (row.word w) := lead_append _ _ good.2.2.2.2.2.1
  obtain ⟨r,h,eq⟩ := split_word good w
  rw [width_eq hb,start,(correct hb _ first).2,List.length_reverse,eq]
  simp only [Phase.high,List.length_append,size] at h ⊢
  omega

/-- Each list entry is a positive ordinary Lychrel number of the
specified width. Any two positions have disjoint forward orbits. -/
def Describes (b digits : Nat) (xs : List Nat) : Prop :=
  (∀ x ∈ xs, 0 < x ∧ width b x = digits ∧ ∀ t, orbit b x t ≠ rev b (orbit b x t)) ∧
  xs.Pairwise (fun x y => ∀ u v, orbit b x u ≠ orbit b y v)

def samples (row : Phase b) (a c n : Nat) := (codes a c n).map (start row)

theorem certify (hb : 1 < b) (phase : Fin p → Phase b) (next : Fin p → Fin p)
    (ok : ∀ i, Valid (phase i) (phase (next i))) (dist : Distinct phase next)
    {s j d : Nat} {tag : Letter → Nat} (rd : ReadOK (phase 0) j d tag)
    (ret : ∀ w, iterate hb (start (phase 0) w) p = start (phase 0) (pad s w))
    (safe : ∀ w, Lychrel hb (start (phase 0) w))
    (cost : ∀ s, ((phase 0).left s).length = wt a c s)
    {k : Nat} (fixed : 2*(phase 0).ends.l.length + (phase 0).core.length = k) (n : Nat) :
    Describes b (k+2*n) (samples (phase 0) a c n) := by
  constructor
  · intro x hx
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp hx
    have h := (equivalence hb _).mp (safe w)
    exact ⟨h.1, by rw [seed_width hb (ok 0) cost, fixed, weighted mem], h.2⟩
  · unfold samples
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i l hi hl lt u v met
    rw [orbit_eq hb, orbit_eq hb] at met
    have same := (weighted (a:=a) (c:=c) (n:=n) (List.getElem_mem hi)).trans
      (weighted (List.getElem_mem hl)).symm
    have eq := equal_weight hb phase next ok dist rd ret same ⟨u,v,met⟩
    exact List.pairwise_iff_getElem.mp (unique a c n) i l hi hl lt eq

theorem ternary_list (n : Nat) :
    Describes 3 (86+2*n) (samples Ternary.row0 21 21 n) :=
  certify (b:=3) (a:=21) (c:=21) (s:=6) (j:=2) (d:=0) (tag:=Ternary.tag) (k:=86)
    (by decide) Ternary.phase Ternary.nextPhase Ternary.valid Ternary.distinct Ternary.readable
    Ternary.returns Ternary.every_code (by decide) (by decide) n

theorem six_a_list (n : Nat) :
    Describes 6 (110+2*n) (samples A.row0 2 3 n) :=
  certify (b:=6) (a:=2) (c:=3) (s:=3) (j:=1) (d:=0) (tag:=A.tag) (k:=110)
    (by decide) A.phase A.nextPhase A.valid A.distinct A.readable
    A.returns A.every_code (by decide) (by decide) n

theorem six_b_list (n : Nat) :
    Describes 6 (112+2*n) (samples B.row0 2 3 n) :=
  certify (b:=6) (a:=2) (c:=3) (s:=3) (j:=1) (d:=5) (tag:=B.tag) (k:=112)
    (by decide) B.phase B.nextPhase B.valid B.distinct B.readable
    B.returns B.every_code (by decide) (by decide) n

theorem ternary_count (n : Nat) :
    ∃ xs, xs.length = count 21 21 n ∧ Describes 3 (86+2*n) xs := by
  exact ⟨samples Ternary.row0 21 21 n, by simp [samples,count], ternary_list n⟩

/-- The two six-base families may be added at a common numeral width. -/
theorem six_count (n : Nat) :
    ∃ xs, xs.length = count 2 3 (n+1) + count 2 3 n ∧ Describes 6 (112+2*n) xs := by
  refine ⟨samples A.row0 2 3 (n+1) ++ samples B.row0 2 3 n,
          by simp [samples,count],?_,?_⟩
  · intro x h
    rcases List.mem_append.mp h with ha | hb
    · rw [show 112+2*n = 110+2*(n+1) by omega]
      exact (six_a_list (n+1)).1 x ha
    · exact (six_b_list n).1 x hb
  · rw [List.pairwise_append]
    refine ⟨(six_a_list (n+1)).2, (six_b_list n).2, ?_⟩
    intro x hx y hy i j eq
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    rw [orbit_eq (b:=6) (by decide), orbit_eq (b:=6) (by decide)] at eq
    exact different_shells w v ⟨i,j,eq⟩

theorem positive (a c n : Nat) : 1 ≤ count a c n := by
  induction n with
  | zero => simp [count_zero]
  | succ n ih => rw [count_step]; omega

private theorem part {x y K m l F : Nat} (lm : l ≤ m) (ln : l ≤ n)
    (h : x^(n-l) ≤ K*y^(n-l)*F) :
    y^(l+1)*x^(m-l)*x^n ≤ x^m*(K*y^(n+1)*F) := by
  have a : x^(m-l)*x^n = x^m*x^(n-l) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show m-l+n = m+(n-l) by omega]
  have d : y^(n+1) = y^(l+1)*y^(n-l) := by
    rw [← Nat.pow_add, show l+1+(n-l) = n+1 by omega]
  rw [Nat.mul_assoc, a, d]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))
  exact Nat.le_of_eq (by ac_rfl)

/-- A positive rational subsolution to the characteristic equation
gives a uniform lower bound, including at small weights. -/
theorem exponential (a c m x y K : Nat) (f : Nat → Nat) (ha : a ≤ m) (hc : c ≤ m)
    (pos : 0 < x) (initial : ∀ n ≤ m, x^n ≤ K*y^n*f n)
    (recurrence : ∀ n, m ≤ n → f (n+1) = f n + f (n-a) + f (n-c))
    (growth : x^(m+1) ≤ y*x^m+y^(a+1)*x^(m-a)+y^(c+1)*x^(m-c))
    (n : Nat) : x^n ≤ K*y^n*f n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n ≤ m
    · exact initial n small
    cases n with
    | zero => omega
    | succ n =>
      have ma : a ≤ n := by omega
      have mc : c ≤ n := by omega
      have h1 := part (m:=m) (l:=0) (n:=n) (by omega) (by omega) (ih n (by omega))
      have h2 := part ha ma (ih (n-a) (by omega))
      have h3 := part hc mc (ih (n-c) (by omega))
      have left : x^m*x^(n+1) = x^(m+1)*x^n := by
        rw [← Nat.pow_add, ← Nat.pow_add, show m+(n+1) = m+1+n by omega]
      have xp : 0 < x^m := Nat.pow_pos pos
      apply Nat.le_of_mul_le_mul_left _ xp
      rw [left,recurrence n (by omega)]
      apply Nat.le_trans (Nat.mul_le_mul_right _ growth)
      simp only [Nat.add_mul, Nat.mul_add]
      exact Nat.add_le_add (Nat.add_le_add (by simpa using h1) h2) h3

theorem ternary_exponential (n : Nat) :
    ∃ xs, Describes 3 (86+2*n) xs ∧ 1136405^n ≤ 15*1000000^n*xs.length := by
  obtain ⟨xs,size,h⟩ := ternary_count n
  refine ⟨xs,h,?_⟩
  rw [size]
  refine exponential 21 21 21 1136405 1000000 15 (count 21 21)
    (by decide) (by decide) (by decide) ?_ ?_ (by decide) n
  · intro i le
    have h : 1136405^i*1000000^(21-i) ≤ 15*1000000^i*1000000^(21-i) := by
      rw [Nat.mul_assoc 15, ← Nat.pow_add, Nat.add_sub_of_le le]
      apply Nat.le_trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by decide : 1000000 ≤ 1136405) _))
      rw [← Nat.pow_add, Nat.add_sub_of_le le]
      decide
    have tmp := Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))
    have big := Nat.mul_le_mul_left (15*1000000^i) (positive 21 21 i)
    exact Nat.le_trans tmp (by simpa using big)
  · intro i le
    rw [count_step, ite_eq_left le]

theorem six_step (n : Nat) (le : 3 ≤ n) :
    count 2 3 (n+1) = count 2 3 n + count 2 3 (n-2) + count 2 3 (n-3) := by
  rw [count_step, ite_eq_left (show 2 ≤ n by omega), ite_eq_left le]

theorem six_exponential (n : Nat) :
    ∃ xs, Describes 6 (112+2*n) xs ∧ 1618033^n ≤ 1000000^n*xs.length := by
  obtain ⟨xs,size,h⟩ := six_count n
  refine ⟨xs,h,?_⟩
  rw [size, ← Nat.one_mul (1000000^n)]
  refine exponential 2 3 3 1618033 1000000 1 (fun k => count 2 3 (k+1)+count 2 3 k)
    (by decide) (by decide) (by decide) ?_ ?_ (by decide) n
  · intro i le
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
  · intro i le
    rw [six_step (i+1) (by omega), show i+1-2 = i-2+1 by omega,
        show i+1-3 = i-3+1 by omega]
    have := six_step i le
    omega

#print axioms OrbitCounts.count_zero
#print axioms OrbitCounts.count_step
#print axioms OrbitCounts.ternary_count
#print axioms OrbitCounts.six_count
#print axioms OrbitCounts.ternary_exponential
#print axioms OrbitCounts.six_exponential

end OrbitCounts
