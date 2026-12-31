import QuarterFlow

namespace DecimalRead.Quarter
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- Equality with the lower slope to bounded additive error along
an unbounded sequence of times. -/
def closeOften (x : Nat) := ∃ k, ∀ m, ∃ n, m≤n ∧ 4*W (O x n)≤n+4*W x+k

def slow (x : Nat) := ∀ i, W (O x (i+4))=W (O x i)+1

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

theorem active (hx : 0<x) (h : ∀ m, run x m=0) (i : Nat) :
    normal (A (O x (9+i)))=true ∧ fee (O x (9+i))=0 := by
  have n (u v : Nat) : run (O x u) v = 0 := by
    have e := h (u+v)
    rw [plus] at e
    omega
  have z : run (O (O x 9) (i+0)) 9=0 := by rw [shift];exact n _ _
  have a := atCut (i:=i) (j:=0) hx (h 9) z (by rw [n];omega)
  dsimp only at a
  rw [n,shift] at a
  exact ⟨a,none (h (9+i+1)) (9+i) (by omega)⟩

theorem circle (hx : 0<x) (a : normal (A x)=true) (b : normal (A (T x))=true)
    (e : fee x=0) :
    (A x=1 ∧ A (T x)=2) ∨ (A x=2 ∧ A (T x)=5) ∨
    (A x=5 ∧ A (T x)=10) ∨ (A x=10 ∧ A (T x)=1) := by
  let test (q h : Nat) :=
    let y := one q h
    !normal q || !normal y || cost q y (up q h) != 0 ||
      ((q==1 && y==2) || (q==2 && y==5) || (q==5 && y==10) || (q==10 && y==1))
  have d : each 18 (fun i => each 2 (test (i+1)))=true := by decide +kernel
  have g := extract (Deficit.eachA (f:=fun q => each 2 (test q)) d hx) (hiBound x 1)
  unfold fee at e
  rw [stepA hx] at b e ⊢
  rw [Deficit.gate hx] at e
  simpa only [test,a,b,e,Bool.not_true,Bool.false_or,bne_self_eq_false,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,or_assoc] using g

theorem permanent (hx : 0<x) (h : ∀ m, run x m=0) : slow (O x 9) := by
  let y := O x 9
  have a (i : Nat) : normal (A (O y i))=true ∧ fee (O y i)=0 := by
    unfold y; rw [shift]; exact active hx h i
  let c := fun j => A (O y j)
  have hy : 0<y := at_pos hx 9
  have step (j : Nat) : (c j=1 ∧ c (j+1)=2) ∨ (c j=2 ∧ c (j+1)=5) ∨
      (c j=5 ∧ c (j+1)=10) ∨ (c j=10 ∧ c (j+1)=1) :=
    circle (at_pos hy j) (a j).1 (a (j+1)).1 (a j).2
  intro i
  have back : c (i+4)=c i := by
    have p := step i
    have q := step (i+1)
    have r := step (i+2)
    have s := step (i+3)
    rw [show i+1+1=i+2 by omega] at q
    rw [show i+2+1=i+3 by omega] at r
    rw [show i+3+1=i+4 by omega] at s
    omega
  unfold c at back
  have e := balance (at_pos hy i) 4
  have u : run (O y i) 4=0 := allZero (fun j _ => by rw [shift]; exact (a _).2)
  rw [shift,back,u] at e
  change W (O y (i+4))=W (O y i)+1
  omega

theorem fourGain (a : slow x) (m : Nat) : W (O x (4*m))=W x+m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,a,ih,Nat.add_assoc]

theorem limit_iff (hx : 0<x) : closeOften x ↔ ∃ i, slow (O x i) := by
  constructor
  · intro h
    obtain ⟨i,r⟩ := stopsPaying hx h
    exact ⟨i+9,by rw [←shift];exact permanent (at_pos hx i) r⟩
  · rintro ⟨i,r⟩
    refine ⟨4*W (O x i),fun m => ⟨i+4*m,by omega,?_⟩⟩
    have a := fourGain r m
    rw [shift] at a
    omega

theorem everyFour (hx : 0<x) (h : slow x) :
    Repeats G x 0 4 ∧ W (O x 4) = W x+1 := by
  refine ⟨?_,h 0⟩
  intro i _
  have e := h (i+1)
  rw [show i+1+4=i+4+1 by omega] at e
  change W (T (O x (i+4)))=W (T (O x i))+1 at e
  rw [gain (at_pos hx _),gain (at_pos hx _),h] at e
  omega

theorem escape (hx : 0<x) (h : ¬ ∃ i, slow (O x i)) :
    ∀ k, ∃ m, ∀ n, m≤n → n+4*W x+k<4*W (O x n) := by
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
    have : ¬ 4*W (O x n)≤n+4*W x+k := fun b => e ⟨n,hn,b⟩
    omega⟩

end DecimalRead.Quarter
