import MidWrite

/-! Intervals for carries, sums and digits. A wrap of the last digit
is enclosed by the entire digit interval. At a required visit we may
intersect the low and high output intervals. -/
namespace FourPhase.Strip
open Middle

structure Box where
  l : Nat
  r : Nat

def has (b : Box) (v : Nat) : Prop := b.l ≤ v ∧ v ≤ b.r
instance (b : Box) (v : Nat) : Decidable (has b v) := by unfold has; infer_instance
def point (v : Nat) : Box := ⟨v,v⟩
def sure (b : Box) (v : Nat) := decide (b.l=v ∧ b.r=v)
def plus (a b : Box) : Box := ⟨a.l+b.l,a.r+b.r⟩
def quotient (a : Box) : Box := ⟨a.l/10,a.r/10⟩
def digit (a : Box) : Box :=
  if a.l/10=a.r/10 then ⟨a.l%10,a.r%10⟩ else ⟨0,9⟩
def meet (a b : Box) : Box := ⟨max a.l b.l,min a.r b.r⟩
def join (t : Nat) (a b : Box) : Box :=
  if t%2=0 then plus a b else plus (meet a b) (meet a b)

theorem single (x : Nat) : has (point x) x := ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem for_sure {x y : Nat} {a : Box} (h : has a x) (v : sure a y = true) : x = y := by
  have := of_decide_eq_true v
  unfold has at h; omega

theorem divide {a : Box} {x : Nat} (l : has a x) :
    has (quotient a) (x/10) ∧ has (digit a) (x%10) := by
  unfold digit quotient has at *
  split <;> dsimp <;> omega

theorem addition {a b : Box} {x y : Nat} (l : has a x) (r : has b y) :
    has (plus a b) (x+y) := by
  unfold has plus at *
  dsimp; omega

theorem joined {t x y : Nat} {a b : Box} (l : has a x) (r : has b y)
    (e : t%2 ≤ 0 ∨ x=y) : has (join t a b) (x+y) := by
  unfold join
  split
  · exact addition l r
  · unfold has meet plus at *
    dsimp; omega

def Fits : List Box → List Nat → Prop
  | [], [] => True
  | b::bs, x::xs => has b x ∧ Fits bs xs
  | _, _ => False

theorem precise (xs : List Nat) : Fits (xs.map point) xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨single _,ih⟩

def enough : List Box → Bool
  | [] => true
  | b::bs => decide (b.l ≤ b.r) && enough bs

theorem nonempty {x : Nat} {xs : List Nat} {bs : List Box} (u : Fits bs (x::xs)) :
    bs ≠ [] := by rintro rfl; contradiction

theorem feasible {xs : List Nat} {bs : List Box} (u : Fits bs xs) :
    enough bs = true := by
  induction bs generalizing xs with
  | nil => rfl
  | cons a bs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [enough]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_trans u.1.1 u.1.2),ih u.2⟩

#print axioms FourPhase.Strip.divide
#print axioms FourPhase.Strip.joined
end FourPhase.Strip
