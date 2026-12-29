import Init

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}

/-- Reverse-and-add has factor 1 in ordinary steps and 10 in growing steps. -/
def H : List Int → Int
  | [] => 1
  | d::w => (d+1)*H w

def D : List Int → Int
  | [] => 1
  | d::w => d*D w

def rest (x : Nat → Int) (i : Nat) := x (i+1)

/-- Contribution of a sequence of changes of neutral carries. -/
def score : List Int → (Nat → Int) → Int
  | [],_ => 0
  | d::w,x => d*(H w*x 0+score w (rest x))

def Small (w : List Int) (x : Nat → Int) :=
  ∀ j, j<w.length → -1≤x j ∧ x j≤1

def Alphabet (w : List Int) := ∀ d ∈ w, d=1 ∨ d=10

inductive Safe : List Int → Int → Int → Prop where
  | end' (b : Int) (lo : 0≤b) (hi : b≤49) : Safe [] b b
  | step {d a b c : Int} {w : List Int} (mode : d=1 ∨ d=10)
      (lo : 0≤a) (hi : a≤49) (pay : d*(10+c)≤(d+1)*a)
      (tail : Safe w c b) : Safe (d::w) a b

theorem Safe.limits (p : Safe w a b) : 0≤a ∧ a≤49 := by
  cases p <;> omega

theorem Safe.modes (p : Safe w a b) : Alphabet w := by
  induction p with
  | end' => simp [Alphabet]
  | step m _ _ _ _ ih =>
    intro d h
    rcases List.mem_cons.mp h with e|e
    · rw [e]; exact m
    exact ih d e

theorem Safe.append (p : Safe u a b) (r : Safe v b c) : Safe (u++v) a c := by
  induction p with
  | end' => exact r
  | step m g h l _ ih => exact .step m g h l (ih r)

theorem products (p : Alphabet w) : 0<D w ∧ D w≤H w := by
  induction w with
  | nil => simp [D,H]
  | cons d w ih =>
    have r := p d List.mem_cons_self
    have q := ih (fun i h => p i (List.mem_cons_of_mem _ h))
    rw [D,H]
    rcases r with rfl|rfl <;> omega

theorem no_five (p : Alphabet w) (e : H w*a%5=0) : a%5=0 := by
  induction w generalizing a with
  | nil => simpa [H] using e
  | cons d w ih =>
    have r := p d List.mem_cons_self
    apply ih (fun i h => p i (List.mem_cons_of_mem _ h))
    rw [H,Int.mul_assoc] at e
    rcases r with rfl|rfl <;> omega

theorem Small.head (p : Small (d::w) x) : -1≤x 0 ∧ x 0≤1 := p _ (by simp)
theorem Small.tail (p : Small (d::w) x) : Small w (rest x) := by
  intro i h; exact p (i+1) (by simpa using h)

theorem safety (p : Safe w a b) (v : Small w x) :
    10*score w x + b*D w ≤ a*H w ∧ -10*score w x + b*D w ≤ a*H w := by
  induction p generalizing x with
  | end' => simp [H,D,score]
  | @step d a b c w mode _ _ pay tail ih =>
    have r := ih v.tail
    have t := products tail.modes
    have pos : 0≤H w := by omega
    have g := Int.mul_le_mul_of_nonneg_left v.head.1 pos
    have h := Int.mul_le_mul_of_nonneg_left v.head.2 pos
    rw [score,H,D,Int.mul_left_comm b d (D w),Int.mul_left_comm a (d+1) (H w)]
    rcases mode with rfl|rfl
    · have z := Int.mul_le_mul_of_nonneg_right (show 10+c≤2*a by omega) pos
      rw [Int.add_mul,Int.mul_assoc] at z
      simp only [Int.mul_one,Int.mul_neg,Int.one_mul] at g h ⊢
      omega
    · have z := Int.mul_le_mul_of_nonneg_right (show 100+10*c≤11*a by omega) pos
      rw [Int.add_mul,Int.mul_assoc,Int.mul_assoc] at z
      simp only [Int.mul_one,Int.mul_neg] at g h
      omega

def Links (w : List Int) (x : Nat → Int) (s t : Int) :=
  H w*s=score w x+D w*t

theorem pull (p : Safe w a b) (r : Small w x) (l : Links w x s t)
    (bnd : -b≤10*t ∧ 10*t≤b) : -a≤10*s ∧ 10*s≤a := by
  have y := safety p r
  have u := products p.modes
  have z : 0 < H w := by omega
  have g := Int.mul_le_mul_of_nonneg_right bnd.1 (Int.le_of_lt u.1)
  have i := Int.mul_le_mul_of_nonneg_right bnd.2 (Int.le_of_lt u.1)
  rw [Int.neg_mul,Int.mul_assoc,Int.mul_comm t] at g
  rw [Int.mul_assoc,Int.mul_comm t] at i
  unfold Links at l
  constructor
  · apply Int.le_of_mul_le_mul_right _ z
    rw [Int.neg_mul,Int.mul_assoc,Int.mul_comm s]
    omega
  apply Int.le_of_mul_le_mul_right _ z
  rw [Int.mul_assoc,Int.mul_comm s]
  omega

theorem peel_flat (l : Links (1::w) x s t) :
    Links w (rest x) (2*s-x 0) t := by
  unfold Links at *
  rw [H,D,score,Int.mul_assoc] at l
  rw [Int.mul_sub,Int.mul_left_comm]
  simp only [Int.one_mul] at l
  omega

theorem peel_gain (l : Links (10::w) x s t) (p : Alphabet w)
    (bnd : -49≤10*s ∧ 10*s≤49) : s=0 ∧ Links w (rest x) (-x 0) t := by
  unfold Links at *
  rw [H,D,score,Int.mul_assoc,Int.mul_assoc 10 (D w)] at l
  have m : H w*s%5=0 := by omega
  have e : s=0 := by have := no_five p m; omega
  rw [e,Int.mul_zero] at l
  rw [Int.mul_neg]
  exact ⟨e,by omega⟩

def Silent (w : List Int) (x : Nat → Int) := ∀ j, j < w.length → x j=0

theorem Silent.cons (z : x 0=0) (r : Silent w (rest x)) :
    Silent (d::w) x := by
  intro j h; cases j with
  | zero => exact z
  | succ j => exact r j (by simpa using h)

theorem closing (p : Safe w a b) (v : Small w x) (l : Links w x s t)
    (bt : -b≤10*t ∧ 10*t≤b) :
    (10∈w → s=0) ∧ (t=0 → s=0 ∧ Silent w x) := by
  induction p generalizing x s with
  | end' =>
    simp [Silent]
    intro e; rw [e] at l; simpa [Links,score,H,D] using l
  | @step d a b c w mode lo hi pay tail ih =>
    have bound := v.head
    rcases mode with rfl|rfl
    · obtain ⟨ i,j ⟩ := ih v.tail (peel_flat l) bt
      constructor
      · intro h
        have := i (by simpa using h)
        omega
      intro e
      obtain ⟨m,n⟩ := j e
      exact ⟨by omega,n.cons (by omega)⟩
    have m := pull (.step (.inr rfl) lo hi pay tail) v l bt
    obtain ⟨e,z⟩ := peel_gain l tail.modes (by omega)
    refine ⟨fun _ => e, fun h => ⟨e,?_⟩⟩
    obtain ⟨f,g⟩ := (ih v.tail z bt).2 h
    exact g.cons (by omega)

theorem strict (p : Alphabet w) (e : 10∈w) : D w < H w := by
  cases w with
  | nil => simp at e
  | cons d w =>
    have m := p d List.mem_cons_self
    have y := products (w:=w) (fun i h => p i (List.mem_cons_of_mem _ h))
    rw [D,H]
    rcases m with rfl|rfl <;> omega

/-- With a closed list of caps, the full integer obstruction detects every change. -/
theorem integral_criterion (p : Safe w a a) (v : Small w x) (grow : 10∈w)
    (l : H w-D w ∣ score w x) : Silent w x := by
  obtain ⟨s,l⟩ := l
  have z : 0<H w-D w := by have := strict p.modes grow; omega
  have y := safety p v
  have bounds : -a≤10*s ∧ 10*s≤a := by
    constructor
    · apply Int.le_of_mul_le_mul_right _ z
      rw [Int.neg_mul,Int.mul_assoc 10,Int.mul_comm s,←l,Int.mul_sub]
      omega
    apply Int.le_of_mul_le_mul_right _ z
    rw [Int.mul_assoc 10,Int.mul_comm s,←l,Int.mul_sub]
    omega
  have link : Links w x s s := by
    unfold Links
    rw [l,Int.sub_mul]; omega
  obtain ⟨r,t⟩ := closing p v link bounds
  exact (t (r grow)).2

end DecimalSignal
