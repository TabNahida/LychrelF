import GuardOrder

/-! Kernels of the digitwise comparison matrix and its complement.
For comparisons, a two-sided zero suffices. For the complement we
also interchange four summands, valid in every commutative monoid. -/
namespace Guard.Order
open Coded
open scoped Classical
variable {b m : Nat} {G : Type} [Zero G] [Add G]
variable {x y : Word b}

def sum (f : Word b → G) : List (Word b) → G
  | [] => 0
  | x::xs => f x + sum f xs

def Unit (G : Type) [Zero G] [Add G] := (∀ x : G, 0+x=x) ∧ (∀ x : G, x+0=x)
def Mix (G : Type) [Add G] := ∀ w x y z : G, (w+x)+(y+z) = (w+y)+(x+z)

noncomputable def dot (m : Nat) (R : Word b → Word b → Prop) (f : Word b → G)
    (y : Word b) := sum (fun x => if R x y then f x else 0) (words b m)

def Vanishes (m : Nat) (R : Word b → Word b → Prop) (f : Word b → G) : Prop :=
  ∀ y : Word b, y.length = m → dot m R f y = 0

theorem all_zero (id : Unit G) (f : Word b → G) (xs : List (Word b))
    (h : ∀ x ∈ xs, f x = 0) : sum f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sum,h x (by simp),id.1,ih (fun u p => h u (by simp [p]))]

theorem one_row (id : Unit G) (f : Word b → G) (xs : List (Word b))
    (nd : xs.Nodup) (mem : y ∈ xs) (h : ∀ x ∈ xs, x ≠ y → f x = 0) :
    sum f xs = f y := by
  induction xs with
  | nil => simp at mem
  | cons u xs ih =>
    obtain ⟨a,c⟩ := List.nodup_cons.mp nd
    rw [sum]
    by_cases eq : u=y
    · subst u
      have z := all_zero id f xs (fun x p => h x (by simp [p]) (by grind))
      rw [z,id.2]
    have m : y ∈ xs := by grind
    rw [h u (by simp) eq,id.1,ih c m (fun x p => h x (by simp [p]))]

theorem hit_kernel (id : Unit G) (f : Word b → G) :
    Vanishes m Below f ↔ ∀ y, y.length = m → f y = 0 := by
  constructor
  · intro vanish
    have step (k : Nat) : ∀ y, y.length = m → wt y < k → f y = 0 := by
      induction k with
      | zero => intro y h s; omega
      | succ k ih =>
        intro y len lt
        have dotzero := vanish y len
        unfold dot at dotzero
        have one (x : Word b) (mem : x ∈ words b m) (ne : x ≠ y) :
            (if Below x y then f x else 0) = 0 := by
          split
          · next a =>
            have eq := (members _ _).mp mem
            have := (strict (eq.trans len.symm) a).resolve_left ne
            exact ih x eq (by omega)
          rfl
        rw [one_row id _ _ (no_repeat b m) ((members _ _).mpr len) one] at dotzero
        simpa [refl y] using dotzero
    exact fun y h => step (wt y+1) y h (by omega)
  · intro h y _
    apply all_zero id
    intro x e
    simp [h x ((members _ _).mp e)]

theorem join (id : Unit G) (mix : Mix G) (f g h : Word b → G) (xs : List (Word b))
    (eq : ∀ x ∈ xs, f x = g x+h x) :
    sum f xs = sum g xs+sum h xs := by
  induction xs with
  | nil => exact (id.1 _).symm
  | cons u xs ih =>
    rw [sum,eq u (by simp),ih (fun x p => eq x (by simp [p])),mix,sum,sum]

def Miss (x y : Word b) := ¬Below x y

theorem miss_kernel (hb : 1 < b) (id : Unit G) (mix : Mix G) (f : Word b → G) :
    Vanishes m Miss f ↔ ∀ y, y.length = m → y ≠ zeros hb m → f y = 0 := by
  constructor
  · intro vanish
    let z := zeros hb m
    let v := fun x => if Miss x z then f x else 0
    have vz : sum v (words b m) = 0 := vanish z (by simp [z,zeros])
    have w : Vanishes m Below v := by
      intro y len
      let left := fun x => if Below x y then v x else 0
      let right := fun x => if Miss x y then f x else 0
      have zeroRight : sum right (words b m) = 0 := vanish y len
      have eval (x : Word b) (mem : x ∈ words b m) : v x = left x+right x := by
        by_cases h : Below x y
        · simp [left,right,Miss,h,id.2]
        have ne : ¬Below x z := fun l =>
          h (by rw [only_bottom hb ((members _ _).mp mem) l]; exact bottom hb _ _)
        simp [left,right,v,Miss,ne,h,id.1]
      change sum left (words b m) = 0
      rw [join id mix v left right _ eval,zeroRight,id.2] at vz
      exact vz
    intro y h ne
    have := (hit_kernel id v).mp w y h
    have no : ¬Below y z := fun a => ne (only_bottom hb h a)
    simpa [v,Miss,no] using this
  · intro h y _
    apply all_zero id
    intro x mem
    by_cases z : x = zeros hb m
    · simp [z,Miss,bottom]
    simp [h x ((members _ _).mp mem) z]

#print axioms Guard.Order.hit_kernel
#print axioms Guard.Order.miss_kernel
end Guard.Order
