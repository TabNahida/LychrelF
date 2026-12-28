import DecimalPhaseColumns

/-!
A rank cannot increase on a closed path. Without closure, strict
increases below or above the middle value fit only near the ends.
-/
namespace DecimalPhase
open Guard.Budget (ten)
open Middle (upper next)
open Ordinary (orbit)
set_option maxHeartbeats 800000

def advance (i : Nat) : Nat → Nat
  | 0 => i
  | t+1 => turn (advance i t)

theorem bounded {i : Nat} (small : i < 17) (t : Nat) : advance i t < 17 := by
  induction t with
  | zero => exact small
  | succ t ih =>
    rw [advance]
    unfold turn
    split <;> first | omega | split <;> first | omega | split <;> omega

theorem positive {x : Nat} (pos : 0 < x) (t : Nat) : 0 < orbit 10 x t := by
  induction t with
  | zero => exact pos
  | succ t ih => exact Nat.add_pos_left ih _

def follows (i x p : Nat) :=
  i < 17 ∧ 0 < x ∧ ∀ t, t < p → upper ten (orbit 10 x t) 0 = rise (advance i t)

def triple (x : Nat) := (A x, B x, C x)
def label (x : Nat) := identify (A x) (B x) (C x)
def slot (x : Nat) := dial (A x) (B x)

def interval (k l r : Nat) (f : Nat → Nat) (P : Nat → Prop) :=
  ∀ t, l ≤ t → t < r → law k (f t) (f (t+1)) (P t)

theorem closed {k r : Nat} {f : Nat → Nat} {P : Nat → Prop}
    (path : interval k 0 r f P) (same : f 0 = f r) (t : Nat) (lt : t < r) : P t := by
  have mono : ∀ x y, x ≤ y → y ≤ r → f x ≤ f y := by
    intro x y le yr
    induction y with
    | zero =>
      rw [show x = 0 by omega]
      exact Nat.le_refl _
    | succ y ih =>
      by_cases eq : x = y+1
      · rw [eq]
        exact Nat.le_refl _
      have a := ih (by omega) (by omega)
      have b := (path y (by omega) (by omega)).2.2
      omega
  have a := mono 0 t (by omega) (by omega)
  have b := mono (t+1) r (by omega) (by omega)
  exact ((path t (by omega) lt).2.2.resolve_left (by omega)).2.2

theorem center {k l r : Nat} {f : Nat → Nat} {P : Nat → Prop}
    (path : interval k l r f P) (t : Nat) (low : l+k ≤ t) (high : t+k < r) : P t := by
  have lower : ∀ j, j ≤ k → ∀ u, l+j ≤ u → u < r → 15+j ≤ f u + k := by
    intro j
    induction j with
    | zero =>
      intro _ u lo hi
      exact (path u lo hi).1
    | succ j ih =>
      intro jk u lo hi
      have a := ih (by omega) (u-1) (by omega) (by omega)
      have b := (path (u-1) (by omega) (by omega)).2.2
      rw [show u-1+1 = u by omega] at b
      omega
  have upper : ∀ j, j ≤ k → ∀ u, l < u → u+j ≤ r → f u+j ≤ 15+k := by
    intro j
    induction j with
    | zero =>
      intro _ u lo hi
      have b := (path (u-1) (by omega) (by omega)).2.1
      rwa [show u-1+1 = u by omega] at b
    | succ j ih =>
      intro jk u lo hi
      have a := ih (by omega) (u+1) (by omega) (by omega)
      have b := (path u (by omega) (by omega)).2.2
      omega
  have a := lower k (by omega) t low (by omega)
  have b := upper k (by omega) (t+1) (by omega) (by omega)
  exact ((path t (by omega) (by omega)).2.2.resolve_left (by omega)).2.2

def readAt (r : Nat → Nat → Nat) (i x t : Nat) := r (advance i t) (orbit 10 x t)
def seen (v : Nat → Nat → Prop) (i x t : Nat) := v (advance i t) (orbit 10 x t)
def both (v : Nat → Nat → Prop) (i x t : Nat) := seen v i x t ∧ seen v i x (t+1)
def edge (i x t : Nat) := linked (advance i t) (orbit 10 x t) (orbit 10 x (t+1))

theorem path1 {i x p : Nat} (f : follows i x p) :
    interval 8 0 p (readAt R1 i x) (both V1 i x) :=
  fun t _ lt => level1 (bounded f.1 t) (positive f.2.1 t) (f.2.2 t lt)

theorem path2 {i x p l r : Nat} (f : follows i x p) (endTime : r ≤ p)
    (v : ∀ t, l ≤ t → t < r → both V1 i x t) :
    interval 12 l r (readAt R2 i x) (both V2 i x) :=
  fun t lo hi => level2 (positive f.2.1 t) (f.2.2 t (by omega)) (v t lo hi)

theorem path3 {i x p l r : Nat} (f : follows i x p) (endTime : r ≤ p)
    (v : ∀ t, l ≤ t → t < r → both V2 i x t) :
    interval 12 l r (readAt R3 i x) (edge i x) :=
  fun t lo hi => level3 (positive f.2.1 t) (f.2.2 t (by omega)) (v t lo hi)

/-- No return is required, just a long enough interval of growth. -/
theorem interior {i x p t : Nat} (f : follows i x p) (lo : 32 ≤ t) (hi : t+32 < p) :
    edge i x t := by
  have a := path2 (l:=8) (r:=p-8) f (by omega)
    (fun u l h => center (path1 f) u (by omega) (by omega))
  have b := path3 (l:=20) (r:=p-20) f (by omega)
    (fun u l h => center a u (by omega) (by omega))
  exact center b t (by omega) (by omega)

/-- A positive return of just three sums, with any number of turns. -/
def repeats (i x p : Nat) := follows i x p ∧ 0 < p ∧ advance i p = i ∧
  triple (orbit 10 x p) = triple x

theorem onLoop {i x p : Nat} (h : repeats i x p) (t : Nat) (lt : t < p) :
    edge i x t := by
  rcases h with ⟨f,_,e,q⟩
  simp only [triple, Prod.mk.injEq] at q
  have a := path1 f
  have a0 : readAt R1 i x 0 = readAt R1 i x p := by
    simp only [readAt,advance,orbit,R1,e,q.1]
  have b := path2 (l:=0) (r:=p) f (Nat.le_refl _) (fun u _ hi => closed a a0 u hi)
  have b0 : readAt R2 i x 0 = readAt R2 i x p := by
    simp only [readAt,advance,orbit,R2,e,q.1,q.2.1]
  have c := path3 (l:=0) (r:=p) f (Nat.le_refl _) (fun u _ hi => closed b b0 u hi)
  have c0 : readAt R3 i x 0 = readAt R3 i x p := by
    simp only [readAt,advance,orbit,R3,e,q.1,q.2.1,q.2.2]
  exact closed c c0 t lt

end DecimalPhase
