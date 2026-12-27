import QuadInside
import QuadTable

/-! The two distinguished prefixes and their complements in the checked table. -/
namespace Quaternary
open Coded
set_option maxHeartbeats 4000000
variable {x y z u v : Tape} {a f i j : Digit} {k m n t : Nat}

open Table

def select (m s : Nat) (A B : Tree) :=
  node m (if 0=s then A else B) (if 1=s then A else B)
    (if 2=s then A else B) (if 3=s then A else B)
    (if 4=s then A else B) (if 5=s then A else B) (if 6=s then A else B)

variable {A B : Tree} {s : Nat}

theorem sel (s m : Nat) (A B : Tree) (a b : Digit) :
    subtree (select m s A B) (a.val+b.val) = if a.val+b.val=s then A else B := by
  have g := inSums a b
  simp only [sums,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with h|h|h|h|h|h|h <;> rw [h] <;> rfl

def need (s : Nat) (A : Tree) := select 0 s A .no
def unlessAt (s : Nat) (A : Tree) := select 31 s A .yes

theorem need_iff : Accept (need s A) x ↔ Head s x ∧ Accept A (core x) := by
  constructor
  · intro e
    by_cases h : 2≤x.length
    · obtain ⟨d,u,f,rfl⟩ := split x h
      rw [Accept.pair_iff,need,sel] at e
      split at e
      · rename_i g
        rw [corePair]
        exact ⟨⟨_,_,_,rfl,g⟩,e⟩
      · exact False.elim (never _ e)
    match x with
    | [] => exact False.elim (Bool.false_ne_true (Accept.nil_iff.mp e))
    | [a] =>
      have q := Accept.one_iff.mp e
      change Nat.testBit 0 (a.val+1)=true at q
      simp at q
    | _::_::_ => simp at h
  · rintro ⟨⟨a,u,b,rfl,e⟩,h⟩
    rw [corePair] at h
    rw [Accept.pair_iff,need,sel,ite_eq_left e]
    exact h

theorem otherwise (h : Head s x → Accept A (core x)) : Accept (unlessAt s A) x := by
  by_cases l : 2≤x.length
  · obtain ⟨a,u,b,rfl⟩ := split x l
    rw [Accept.pair_iff,unlessAt,sel]
    split
    · rename_i e
      simpa only [corePair] using h ⟨a,u,b,rfl,e⟩
    · exact always _
  match x with
  | [] => exact .nil rfl
  | [a] =>
    have v : ∀ d : Digit, Nat.testBit 31 (d.val+1)=true := by decide
    exact .one (v a)
  | _::_::_ => simp at l

def path : List Nat → Tree
  | [] => .yes
  | s::ss => need s (path ss)
def miss : List Nat → Tree
  | [] => .no
  | s::ss => unlessAt s (miss ss)

theorem tag_iff (ss : List Nat) : Accept (path ss) x ↔ Tag ss x := by
  induction ss generalizing x with
  | nil => exact ⟨fun _ => True.intro,fun _ => always _⟩
  | cons s ss ih => rw [Tag,path,need_iff,ih]

theorem escape {ss : List Nat} (h : ¬ Tag ss x) : Accept (miss ss) x := by
  induction ss generalizing x with
  | nil => exact False.elim (h True.intro)
  | cons s ss ih =>
    rw [miss]
    exact otherwise fun a => ih (fun e => h ⟨a,e⟩)

abbrev Bad (x : Tape) := Tag [6,4,3,5] x

theorem pass (h : ¬ Head 3 x) (n : ¬ Bad x) : Accept p12 x := by
  have e : Accept p9 x := escape n
  by_cases l : 2≤x.length
  · obtain ⟨a,u,b,rfl⟩ := split x l
    have g := inSums a b
    rw [Accept.pair_iff] at e ⊢
    simp only [sums,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with v|v|v|v|v|v|v <;> rw [v] at e ⊢ <;> first
    | exact e
    | exact False.elim (h ⟨_,_,_,rfl,v⟩)
  match x with
  | [] => exact .nil rfl
  | [a] => exact .one ((show ∀ d : Digit, Nat.testBit 31 (d.val+1)=true by decide) a)
  | _::_::_ => simp at l

end Quaternary
