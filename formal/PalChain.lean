import PalColumns

/-! Track a row of consecutive palindromes. Either all digits simply
    double or a mask of equal nonzero digits is replaced by adjacent sums. -/
namespace PalSteps
open Middle Ordinary
set_option maxHeartbeats 2400000
variable {b x y i n j t : Nat} {hb : 1<b}

def Alive (b x : Nat) : Prop := 0<x ∧ rev b x=x
def Chain (b x n : Nat) : Prop := 0<x ∧ ∀ i, i≤n → rev b (orbit b x i)=orbit b x i
def bit (a : Nat) := if a=0 then 0 else 1
def overlap (hb : 1<b) (x y : Nat) : Prop :=
  low hb y 0=1 ∧ ∀ j, low hb y (j+1)=bit (low hb x j)+bit (low hb x (j+1))
def mono (hb : 1<b) (x k : Nat) : Prop := ∀ j, low hb x j=0 ∨ low hb x j=k
def sparse (hb : 1<b) (x : Nat) : Prop := ∀ j, low hb x j=0 ∨ low hb x (j+1)=0

theorem Alive.lead (hb : 1<b) (h : Alive b x) : 0<low hb x 0 := by
  rw [←equalEnds hb h.2]
  exact leading hb h.1

theorem Alive.row (hb : 1<b) (h : Alive b x) (i : Nat) :
    pair hb x i=2*low hb x i := by
  rw [pair,equalEnds hb h.2]
  omega

theorem Chain.head (c : Chain b x n) : Alive b x := ⟨c.1,c.2 0 (by omega)⟩

theorem Chain.out (c : Chain b x n) : Alive b (orbit b x n) := by
  refine ⟨?_,c.2 _ (Nat.le_refl _)⟩
  have : 0<x := c.1
  clear c
  induction n with
  | zero => exact this
  | succ n ih => simp only [orbit];omega

theorem runAfter (b x n j : Nat) : orbit b x (n+j)=orbit b (orbit b x n) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,orbit,ih];rfl

theorem Chain.cut (c : Chain b x n) (h : j≤n) : Chain b x j :=
  ⟨c.1,fun i e => c.2 i (by omega)⟩

theorem Chain.part (c : Chain b x n) (h : j+t≤n) : Chain b (orbit b x j) t := by
  refine ⟨(c.cut (j:=j) (by omega)).out.1,?_⟩
  intro i u
  rw [←runAfter]
  exact c.2 _ (by omega)

theorem Chain.join (f : Chain b x n) (g : Chain b (orbit b x n) j) : Chain b x (n+j) := by
  refine ⟨f.1,?_⟩
  intro i h
  by_cases k : i≤n
  · exact f.2 i k
  rw [show i=n+(i-n) by omega,runAfter]
  exact g.2 _ (by omega)

theorem Chain.more (f : Chain b x n) (g : rev b (next b (orbit b x n))=next b (orbit b x n)) :
    Chain b x (n+1) := by
  refine ⟨f.1,?_⟩
  intro i h
  by_cases k : i≤n
  · exact f.2 i k
  rw [show i=n+1 by omega]
  exact g

theorem quietDigits (l : Alive b x) (q : Quiet hb x) (i : Nat) :
    low hb (next b x) i=2*low hb x i := by
  obtain ⟨z,h⟩ := quietOK l.1 q
  by_cases u : i<width hb x
  · rw [still z h i u,l.row hb]
  have w := (grows hb x l.1).1
  rw [blank hb (show width hb (next b x)≤i by omega),blank hb (by omega)]

theorem overlap_of_mask (l : Alive b x) (q : Mask hb x) :
    overlap hb x (next b x) := by
  obtain ⟨z,h⟩ := maskOK l.1 q
  refine ⟨(equalEnds hb h 0).symm.trans ((grows hb x l.1).2 z),?_⟩
  have m (i : Nat) : 2*low hb x i=0 ∨ 2*low hb x i=b+1 := by
    by_cases u : i<width hb x
    · rw [←l.row hb];exact q i u
    simp [blank hb (Nat.le_of_not_gt u)]
  have e (i : Nat) : upper hb x i=bit (low hb x i) := by
    by_cases u : i<width hb x
    · have f := transfer (.inr q) u
      have a := q i u
      rw [l.row hb] at f a
      rw [←balanced (.inr q) u]
      unfold bit;split <;> omega
    rw [upZero hb (Nat.le_of_not_gt u),blank hb (Nat.le_of_not_gt u)];rfl
  intro i
  by_cases u : i<width hb x
  · have g := high_column hb x i u
    rw [z,equalEnds hb h,e i,e (i+1),l.row hb] at g
    have w := m i
    by_cases j : low hb x i=0
    · simp [j,bit] at g ⊢
      exact g.symm
    simp only [bit,ite_eq_right j,Nat.mul_one] at g ⊢
    omega
  have w := (grows hb x l.1).1
  rw [blank hb (show width hb (next b x)≤i+1 by omega),
    blank hb (show width hb x≤i by omega),blank hb (show width hb x≤i+1 by omega)];rfl

def fits (hb : 1<b) (x t : Nat) := ∀ j, 2^t*low hb x j<b
def scaled (hb : 1<b) (x t : Nat) :=
  ∀ j, low hb (orbit b x t) j=2^t*low hb x j

theorem scaled.fit (h : scaled hb x t) : fits hb x t := by
  intro j
  rw [←h j];exact small hb _ _

theorem fitSteps (l : Alive b x) (h : fits hb x t) : Chain b x t ∧ scaled hb x t := by
  induction t with
  | zero =>
    refine ⟨⟨l.1,?_⟩,?_⟩
    · intro i s
      rw [show i=0 by omega]
      exact l.2
    intro i;rw [Nat.pow_zero,Nat.one_mul];rfl
  | succ t ih =>
    have h2 (i : Nat) : 2*(2^t*low hb x i)<b := by
      rw [←Nat.mul_assoc,←Nat.pow_succ'];exact h i
    obtain ⟨c,r⟩ := ih (fun i => by have := h2 i;omega)
    have q : Quiet hb (orbit b x t) := by
      intro i _
      rw [c.out.row hb,r i];exact h2 i
    refine ⟨c.more (quietOK c.out.1 q).2,?_⟩
    intro i
    change low hb (next b (orbit b x t)) i=_
    rw [quietDigits c.out q,r i,Nat.pow_succ',Nat.mul_assoc]

end PalSteps
