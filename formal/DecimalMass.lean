import Std

/-!
Weighted paths in a decimal marker graph and uniqueness of a horizontal
row. The carry offset in the high equation is stored after adding one.
The argument works for either width change and for paths of any length.
-/
namespace DecimalTypical

variable {α : Type}

def applyRow (arcs : List (Nat × α)) (v : α → Nat) : Nat :=
  (arcs.map fun e => e.1*v e.2).sum

theorem scale (arcs : List (Nat × α)) (f h : α → Nat)
    (a b : Nat) (le : ∀ i, a*f i ≤ b*h i) :
    a*applyRow arcs f ≤ b*applyRow arcs h := by
  induction arcs with
  | nil => simp [applyRow]
  | cons e rest ih =>
    change a*(e.1*f e.2+applyRow rest f) ≤ b*(e.1*h e.2+applyRow rest h)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm a,Nat.mul_left_comm b]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (le _)) ih

def ways (arcs : α → List (Nat × α)) : Nat → α → Nat
  | 0, _ => 1
  | n+1, i => applyRow (arcs i) (ways arcs n)

theorem abundance (arcs : α → List (Nat × α)) (v : α → Nat) (cap : Nat)
    (hi : ∀ i, v i ≤ cap) (eq : ∀ i, 73*v i ≤ 4*applyRow (arcs i) v)
    (n : Nat) (i : α) :
    73^n*v i ≤ 4^n*cap*ways arcs n i := by
  induction n generalizing i with
  | zero => simpa [ways] using hi i
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,ways,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (eq i))
    rw [Nat.mul_left_comm (73^n),Nat.mul_comm (4^n) 4,
        Nat.mul_assoc 4 (4^n),Nat.mul_assoc 4]
    exact Nat.mul_le_mul_left 4 (scale (arcs i) v (ways arcs n) (73^n) (4^n*cap) ih)

structure Column where
  a : Nat
  c : Nat
  high : Nat
  low : Nat

def Fits (m : Nat) (endA endC : Nat) : Nat → Nat → List Nat → List Column → Prop
  | a,c,[],[] => a = endA ∧ c = endC
  | a,c,q::qs,x::xs =>
    x.high < 10 ∧ x.low < 10 ∧
    q+10*a = m*x.high+x.a+9 ∧ q+c = x.low+10*x.c ∧
    Fits m endA endC x.a x.c qs xs
  | _,_,_,_ => False

variable {m r s a b c d : Nat} {qs : List Nat} {xs ys : List Column}

/-- An offset difference of at least m cannot disappear in later columns. -/
theorem close (mode : m = 1 ∨ m = 10)
    (x : Fits m r s a c qs xs) (y : Fits m r s b d qs ys) :
    a < b+m ∧ b < a+m := by
  induction qs generalizing a b c d xs ys with
  | nil =>
    cases xs <;> cases ys <;> simp only [Fits] at x y <;> omega
  | cons q qs ih =>
    cases xs with
    | nil => exact False.elim x
    | cons u us =>
      cases ys with
      | nil => exact False.elim y
      | cons v vs =>
        rw [Fits] at x y
        obtain ⟨p,_,eq,_,xt⟩ := x
        obtain ⟨z,_,eq',_,yt⟩ := y
        have h := ih xt yt
        rcases mode with rfl|rfl <;> omega

/-- With fixed ends, even the intermediate tags are unambiguous. -/
theorem unique (mode : m = 1 ∨ m = 10)
    (x : Fits m r s a c qs xs) (y : Fits m r s a c qs ys) : xs = ys := by
  induction qs generalizing a c xs ys with
  | nil => cases xs <;> cases ys <;> simp_all [Fits]
  | cons q qs ih =>
    cases xs with
    | nil => exact False.elim x
    | cons u us =>
      cases ys with
      | nil => exact False.elim y
      | cons v vs =>
        rw [Fits] at x y
        obtain ⟨p,l,eq,f,xt⟩ := x
        obtain ⟨z,k,eq',f',yt⟩ := y
        have h := close mode xt yt
        have uv : u = v := by
          have hfields : u.a = v.a ∧ u.c = v.c ∧ u.high = v.high ∧ u.low = v.low := by
            rcases mode with rfl|rfl <;> omega
          cases u; cases v
          exact Column.mk.injEq _ _ _ _ _ _ _ _ |>.mpr hfields
        subst v
        rw [ih xt yt]

def Grid : List Nat → List Nat → List (List Column) → Prop
  | [],_,[] => True
  | m::ms,w,u::us => (m = 1 ∨ m = 10) ∧ Fits m 1 0 1 0 w u ∧
      Grid ms (u.map fun x => x.high+x.low) us
  | _,_,_ => False

theorem grid_unique {g q : List Nat} {u v : List (List Column)}
    (x : Grid g q u) (y : Grid g q v) : u = v := by
  induction g generalizing q u v with
  | nil => cases u <;> cases v <;> simp_all [Grid]
  | cons m ms ih =>
    cases u with
    | nil => exact False.elim x
    | cons r rs =>
      cases v with
      | nil => exact False.elim y
      | cons a as' =>
        rw [Grid] at x y
        have := unique x.1 x.2.1 y.2.1
        subst a
        rw [ih x.2.2 y.2.2]

theorem exponent : 400^165 < 10^122 * 73^165 := by decide

#print axioms DecimalTypical.abundance
#print axioms DecimalTypical.unique
#print axioms DecimalTypical.grid_unique
#print axioms DecimalTypical.exponent
end DecimalTypical
