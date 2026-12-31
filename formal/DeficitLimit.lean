import DeficitNeighbour

namespace DecimalRead.Deficit
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- The signed deficit n - 2 * (W (O x n) - W x) returns below some
fixed ceiling at arbitrarily late times. No proportional error is allowed. -/
def closeOften (x : Nat) : Prop := ∃ k, ∀ m, ∃ n, m≤n ∧ n+2*W x ≤ 2*W (O x n)+k
def alternates (x : Nat) : Prop := ∀ i, G (O x i)+G (O x (i+1))=1

theorem plateau (b : ∀ n, run x n ≤ run x i+k) :
    ∃ j, i≤j ∧ ∀ m, run (O x j) m=0 := by
  induction k generalizing i with
  | zero =>
    exact ⟨i,Nat.le_refl _,fun m => by have a := b (i+m); rw [plus] at a; omega⟩
  | succ k ih =>
    by_cases h : ∃ t, run x i < run x (i+t)
    · obtain ⟨t,ht⟩ := h
      obtain ⟨j,a,u⟩ := ih (i:=i+t) (fun n => by have := b n; omega)
      exact ⟨j,by omega,u⟩
    refine ⟨i,Nat.le_refl _,?_⟩
    intro m
    have q : ¬ run x i < run x (i+m) := fun e => h ⟨m,e⟩
    rw [plus] at q
    omega

theorem stopsPaying (hx : 0<x) (h : closeOften x) :
    ∃ j, ∀ m, run (O x j) m=0 := by
  obtain ⟨k,good⟩ := h
  have b (m : Nat) : run x m ≤ run x 0 + (k+price (A x)) := by
    obtain ⟨n,le,low⟩ := good m
    have eq := balance hx n
    have r := monotone x le
    omega
  obtain ⟨j,_,z⟩ := plateau b
  exact ⟨j,z⟩

theorem permanent (hx : 0<x) (h : ∀ m, run x m=0) :
    alternates x ∧ VanLandingham.Lychrel 10 x ∧ Coded.Lychrel ten (T x) := by
  have v (i : Nat) : run (O x i) 12=0 := by
    have u := h (i+12)
    rw [plus] at u
    omega
  exact ⟨fun i => freeBlock (at_pos hx i) (v i),
    clearTail hx (fun i => first_safe (at_pos hx i) (v i))⟩

theorem doubleGain (hx : 0<x) (a : alternates x) (t : Nat) :
    W (O x (2*t))=W x+t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have step := a (2*t)
    rw [Nat.mul_succ]
    change W (T (O x (2*t+1)))=_
    rw [gain (at_pos hx _)]
    change W (T (O x (2*t)))+_=_
    rw [gain (at_pos hx _)]
    omega

theorem recurring (hx : 0<x) (a : alternates (O x i)) : closeOften x := by
  refine ⟨i+2*W x,fun m => ⟨i+2*m,by omega,?_⟩⟩
  have v := doubleGain (at_pos hx i) a m
  rw [shift] at v
  omega

theorem limit_iff (hx : 0<x) :
    closeOften x ↔ ∃ i, alternates (O x i) := by
  constructor
  · intro h
    obtain ⟨i,q⟩ := stopsPaying hx h
    exact ⟨i,(permanent (at_pos hx i) q).1⟩
  · rintro ⟨i,q⟩
    exact recurring hx q

theorem limitTail (hx : 0<x) (h : closeOften x) :
    ∃ i, alternates (O x i) ∧ VanLandingham.Lychrel 10 (O x i) ∧
      Coded.Lychrel ten (O x (i+1)) := by
  obtain ⟨i,q⟩ := stopsPaying hx h
  exact ⟨i,permanent (at_pos hx i) q⟩

theorem escape (hx : 0<x) (h : ¬ ∃ i, alternates (O x i)) :
    ∀ k, ∃ m, ∀ n, m≤n → 2*W (O x n)+k < n+2*W x := by
  intro k
  apply Classical.byContradiction
  intro u
  apply h
  apply (limit_iff hx).mp
  refine ⟨k,?_⟩
  intro m
  apply Classical.byContradiction
  intro e
  exact u ⟨m,fun n hn => by
    have : ¬ n+2*W x ≤ 2*W (O x n)+k := fun b => e ⟨n,hn,b⟩
    omega⟩

end DecimalRead.Deficit
