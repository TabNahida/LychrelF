import GuardAll
import GuardKernel

/-! Connect the abstract kernels to actual finite-horizon tests on a
restriction of the ordinary middle digit cut in every base. -/
namespace Guard.Order
open Coded
open scoped Classical
open Splice
variable {b m : Nat} {G : Type} [Zero G] [Add G]

theorem change_table (R S : Word b → Word b → Prop) (f : Word b → G)
    (e : ∀ x y, x.length = m → y.length = m → (R x y ↔ S x y)) :
    Vanishes m R f ↔ Vanishes m S f := by
  have equal (y : Word b) (len : y.length = m) : dot m R f y = dot m S f y := by
    have same (xs : List (Word b)) (ok : ∀ x ∈ xs, x.length = m) :
        sum (fun x => if R x y then f x else 0) xs =
        sum (fun x => if S x y then f x else 0) xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [sum,e x y (ok x (by simp)) len,ih (fun z p => ok z (by simp [p]))]
    exact same _ (fun x p => (members _ _).mp p)
  exact ⟨fun h y len => (equal y len).symm.trans (h y len),
         fun h y len => (equal y len).trans (h y len)⟩

variable (hb : 1 < b)
def avoids (a : Word b) (u t : Nat) (X Y : Word b) :=
  Avoid b (layout hb a u X Y) (t+1)

theorem matrix {a : Word b} {t : Nat} (ok : Valid hb a t) (m u : Nat)
    (id : Unit G) (mix : Mix G) (f : Word b → G) :
    (Vanishes m (fun x y => ¬avoids hb a u t x y) f ↔
      ∀ y, y.length = m → f y = 0) ∧
    (Vanishes m (avoids hb a u t) f ↔
      ∀ y, y.length = m → y ≠ zeros hb m → f y = 0) := by
  have avoid (x y : Word b) (p : x.length=m) (q : y.length=m) :
      avoids hb a u t x y ↔ Miss x y :=
    (ok.2 u x y (p.trans q.symm)).2.2.2.2
  have hit (x y : Word b) (p : x.length=m) (q : y.length=m) :
      ¬avoids hb a u t x y ↔ Below x y := by
    rw [avoid x y p q,Miss]; exact ⟨Classical.byContradiction,fun h n => n h⟩
  exact ⟨(change_table _ Below f hit).trans (hit_kernel id f),
         (change_table _ Miss f avoid).trans (miss_kernel hb id mix f)⟩

#print axioms Guard.Order.matrix
end Guard.Order
