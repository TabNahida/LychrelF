import Earliest

/-!
A proof checker for symbolic base-b words on two nonnegative parameters.
A coefficientwise comparison can certify an inequality everywhere.
Inconclusive comparisons require the domain to be split first.
-/
namespace AffineAudit
open Ordinary PowerBases PowerAncestors

structure Form where
  n : Nat
  x : Nat
  y : Nat
deriving DecidableEq, Repr

def K (n : Nat) : Form := ⟨n,0,0⟩
def Form.eval (a : Form) (s t : Nat) := a.n + a.x*s + a.y*t
def Form.plus (a b : Form) : Form := ⟨a.n+b.n,a.x+b.x,a.y+b.y⟩
def Form.minus (a b : Form) : Form := ⟨a.n-b.n,a.x-b.x,a.y-b.y⟩
def Form.le (a b : Form) := decide (a.n ≤ b.n ∧ a.x ≤ b.x ∧ a.y ≤ b.y)
def Form.lt (a b : Form) := decide (a.n < b.n ∧ a.x ≤ b.x ∧ a.y ≤ b.y)
def Form.apart (a b : Form) := a.lt b || b.lt a

variable {a b d v w : Form} {xs ys : List Form} {c s t k i j : Nat}
def atPoint (s t : Nat) (a : Form) := a.eval s t
def word (s t : Nat) (xs : List Form) := xs.map (atPoint s t)

@[simp] theorem constant (c s t) : (K c).eval s t = c := by simp [K,Form.eval]
@[simp] theorem add (a b : Form) (s t : Nat) :
    (a.plus b).eval s t = a.eval s t + b.eval s t := by simp [Form.plus,Form.eval]; grind

theorem le_eval (ok : a.le b) : a.eval s t ≤ b.eval s t := by
  obtain ⟨h,p,q⟩ := of_decide_eq_true ok
  have := Nat.mul_le_mul_right s p
  have := Nat.mul_le_mul_right t q
  unfold Form.eval; omega

theorem lt_eval (ok : a.lt b) : a.eval s t < b.eval s t := by
  obtain ⟨h,p,q⟩ := of_decide_eq_true ok
  have := Nat.mul_le_mul_right s p
  have := Nat.mul_le_mul_right t q
  unfold Form.eval; omega

theorem apart_eval (ok : a.apart b) : a.eval s t ≠ b.eval s t := by
  rw [Form.apart,Bool.or_eq_true] at ok
  rcases ok with h|h
  · exact Nat.ne_of_lt (lt_eval h)
  · exact Nat.ne_of_gt (lt_eval h)

theorem subtract (ok : a.le b) :
    (b.minus a).eval s t + a.eval s t = b.eval s t := by
  obtain ⟨h,p,q⟩ := of_decide_eq_true ok
  simp [Form.minus,Form.eval,Nat.sub_mul]
  have := Nat.mul_le_mul_right s p
  have := Nat.mul_le_mul_right t q
  omega

/-- Emit low digits first. A later range check validates all digits. -/
def columns (b : Form) (c : Nat) : List Form → List Form → List Form
  | a::xs, d::ys =>
    let r := (a.plus d).plus (K c)
    if b.le r then r.minus b :: columns b 1 xs ys else r :: columns b 0 xs ys
  | _,_ => if c = 0 then [] else [K c]

def next (b : Form) (xs : List Form) := (columns b 0 xs.reverse xs).reverse

theorem addition (len : xs.length = ys.length) :
    low (b.eval s t) (word s t (columns b c xs ys)) =
      low (b.eval s t) (word s t xs) + low (b.eval s t) (word s t ys) + c := by
  induction xs generalizing c ys with
  | nil =>
    cases ys with
    | nil =>
      by_cases h : c = 0 <;> simp [columns,h,word,atPoint,low]
    | cons => simp at len
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons d ys =>
      have eq := Nat.succ.inj len
      have step (i) := ih (c:=i) eq
      simp only [columns]
      split
      · rename_i keep
        have diff := subtract (s:=s) (t:=t) keep
        simp only [add,constant] at diff
        simp only [word,atPoint,List.map_cons,low] at step ⊢
        rw [step]
        grind
      · simp only [word,atPoint,List.map_cons,low] at step ⊢
        rw [step]
        simp only [add,constant]
        grind

def valid (b : Form) (xs : List Form) :=
  match xs with
  | [] => false
  | a::_ => decide (0 < a.n) && xs.all (fun d => d.lt b)

theorem canonical_of (ok : valid b xs) :
    canonical (b.eval s t) (word s t xs) := by
  cases xs with
  | nil => simp [valid] at ok
  | cons d ds =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    constructor
    · intro z hz
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hz
      exact lt_eval (ok.2 f hf)
    · simp [word,atPoint,Form.eval]
      omega

theorem step (hb : 1 < b.eval s t) (ok : valid b xs) (ok' : valid b (next b xs)) :
    read (b.eval s t) (word s t xs) + rev (b.eval s t) (read (b.eval s t) (word s t xs)) =
      read (b.eval s t) (word s t (next b xs)) := by
  have x := canonical_of (s:=s) (t:=t) ok
  have r := canonical_of (s:=s) (t:=t) ok'
  have revx : allowed (b.eval s t) (word s t xs).reverse := by simpa [allowed] using x.1
  rw [reverse hb x,← low_reverse hb x.1,← low_reverse hb revx,← low_reverse hb r.1]
  have sum := addition (s:=s) (t:=t) (b:=b) (c:=0) (List.length_reverse (as:=xs))
  simpa only [word,next,List.map_reverse,List.reverse_reverse,Nat.add_zero] using sum.symm

/-- A single pair can certify disagreement throughout a parameter domain. -/
def mismatch : List Form → List Form → Bool
  | a::xs, d::ys => a.apart d || mismatch xs ys
  | _,_ => false

theorem different (h : mismatch xs ys) : word s t xs ≠ word s t ys := by
  induction xs generalizing ys with
  | nil => simp [mismatch] at h
  | cons a xs ih =>
    cases ys with
    | nil => simp [mismatch] at h
    | cons d ys =>
      rw [mismatch,Bool.or_eq_true] at h
      intro eq
      have e : (a.eval s t :: word s t xs) = (d.eval s t :: word s t ys) := eq
      rcases h with h|h
      · exact apart_eval h (List.cons.inj e).1
      · exact ih h (List.cons.inj e).2

def compare (b : Form) (xs : List Form) (k : Nat) : Nat → Bool
  | 0 => valid b xs && (if k = 0 then decide (xs = xs.reverse) else mismatch xs xs.reverse)
  | j+1 => valid b xs && (if k = 0 then decide (xs = xs.reverse)
             else mismatch xs xs.reverse && compare b (next b xs) (k-1) j)

theorem compared (yes : compare b xs k j) : valid b xs := by
  cases j <;> simp only [compare,Bool.and_eq_true] at yes <;> exact yes.1

def through (B X k j : Nat) :=
  (∀ i, i < k → i ≤ j → orbit B X i ≠ rev B (orbit B X i)) ∧
  (k ≤ j → orbit B X k = rev B (orbit B X k))

theorem agree_eval (hb : 1 < b.eval s t) (ok : valid b xs) (eq : xs = xs.reverse) :
    read (b.eval s t) (word s t xs) = rev (b.eval s t) (read (b.eval s t) (word s t xs)) := by
  rw [reverse hb (canonical_of ok)]
  have h := congrArg (word s t) eq
  rw [show word s t xs.reverse = (word s t xs).reverse by simp [word]] at h
  exact congrArg (read _) h

theorem disagree_eval (hb : 1 < b.eval s t) (ok : valid b xs) (diff : mismatch xs xs.reverse) :
    read (b.eval s t) (word s t xs) ≠ rev (b.eval s t) (read (b.eval s t) (word s t xs)) := by
  intro pal
  apply different (s:=s) (t:=t) diff
  rw [show word s t xs.reverse = (word s t xs).reverse by simp [word]]
  exact Earliest.mirror hb (canonical_of ok) pal

theorem sound (hb : 1 < b.eval s t) (verified : compare b xs k j) :
    through (b.eval s t) (read (b.eval s t) (word s t xs)) k j := by
  induction j generalizing k xs with
  | zero =>
    simp only [compare,Bool.and_eq_true] at verified
    obtain ⟨ok,p⟩ := verified
    by_cases index : k = 0
    · subst k
      simp only [ite_true,decide_eq_true_eq] at p
      exact ⟨by omega,fun _ => agree_eval hb ok p⟩
    rw [ite_eq_right index] at p
    exact ⟨fun i _ le => by rw [show i = 0 by omega]; exact disagree_eval hb ok p,by omega⟩
  | succ j ih =>
    simp only [compare,Bool.and_eq_true] at verified
    obtain ⟨ok,p⟩ := verified
    cases k with
    | zero =>
      simp only [ite_true,decide_eq_true_eq] at p
      exact ⟨by omega,fun _ => agree_eval hb ok p⟩
    | succ k =>
      simp only [Nat.succ_ne_zero,ite_false,Bool.and_eq_true,Nat.succ_sub_one] at p
      have eq := step hb ok (compared p.2)
      obtain ⟨diff,hit⟩ := ih p.2
      constructor
      · rintro (_|i) lt le
        · exact disagree_eval hb ok p.1
        rw [VanLandingham.shift,eq]
        exact diff i (by omega) (by omega)
      · intro le
        rw [VanLandingham.shift,eq]
        exact hit (by omega)

/-- Each binary split covers all nonnegative integer pairs.
X and Y separate zero. D and E differ in which side owns the diagonal. -/
inductive Plan where
  | leaf (k : Nat)
  | X (l r : Plan)
  | Y (l r : Plan)
  | D (l r : Plan)
  | E (l r : Plan)

def Form.x0 (a : Form) : Form := ⟨a.n,0,a.y⟩
def Form.x1 (a : Form) : Form := ⟨a.n+a.x,a.x,a.y⟩
def Form.y0 (a : Form) : Form := ⟨a.n,a.x,0⟩
def Form.y1 (a : Form) : Form := ⟨a.n+a.y,a.x,a.y⟩
def Form.down (a : Form) : Form := ⟨a.n,a.x,a.x+a.y⟩
def Form.up (a : Form) : Form := ⟨a.n,a.x+a.y,a.y⟩

def audit (p : Form → Form → Nat → Bool) (v w : Form) : Plan → Bool
  | .leaf k => p v w k
  | .X l r => audit p v.x0 w.x0 l && audit p v.x1 w.x1 r
  | .Y l r => audit p v.y0 w.y0 l && audit p v.y1 w.y1 r
  | .D l r => audit p v.down w.down l && audit p v.y1.up w.y1.up r
  | .E l r => audit p v.x1.down w.x1.down l && audit p v.up w.up r

theorem cover {p : Form → Form → Nat → Bool} {q : Nat → Nat → Prop} {tree : Plan}
    (leaf : ∀ v w k, p v w k → ∀ s t, q (v.eval s t) (w.eval s t))
    (ok : audit p v w tree) (s t : Nat) : q (v.eval s t) (w.eval s t) := by
  induction tree generalizing v w s t with
  | leaf k => exact leaf v w k ok s t
  | X l r ih jh =>
    rw [audit,Bool.and_eq_true] at ok
    cases s with
    | zero => simpa [Form.x0,Form.eval] using ih ok.1 0 t
    | succ s => simpa [Form.x1,Form.eval,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using jh ok.2 s t
  | Y l r ih jh =>
    rw [audit,Bool.and_eq_true] at ok
    cases t with
    | zero => simpa [Form.y0,Form.eval] using ih ok.1 s 0
    | succ t => simpa [Form.y1,Form.eval,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm] using jh ok.2 s t
  | D l r ih jh =>
    rw [audit,Bool.and_eq_true] at ok
    by_cases le : t ≤ s
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
      have eq (a : Form) : a.eval (t+d) t = a.down.eval d t := by
        simp [Form.eval,Form.down]; grind
      rw [eq,eq]
      exact ih ok.1 d t
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : s+1 ≤ t)
      have eq (a : Form) : a.eval s (s+1+d) = a.y1.up.eval s d := by
        simp [Form.eval,Form.up,Form.y1]; grind
      rw [eq,eq]
      exact jh ok.2 s d
  | E l r ih jh =>
    rw [audit,Bool.and_eq_true] at ok
    by_cases le : s ≤ t
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
      have eq (a : Form) : a.eval s (s+d) = a.up.eval s d := by
        simp [Form.eval,Form.up]; grind
      rw [eq,eq]
      exact jh ok.2 s d
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : t+1 ≤ s)
      have eq (a : Form) : a.eval (t+1+d) t = a.x1.down.eval d t := by
        simp [Form.eval,Form.down,Form.x1]; grind
      rw [eq,eq]
      exact ih ok.1 d t

#print axioms AffineAudit.sound
#print axioms AffineAudit.cover
end AffineAudit
