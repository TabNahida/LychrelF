import BitQuads

/-! Replace four v-blocks of one carry sequence by a single
v-step path. Unfolding at an odd column swaps the two pairs. -/
namespace Ribbon.Binary.Four
open Overlap Farey
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {v n i j : Nat} {X Y : Word} {S : Nat → State} {c d : Nat → Bool}

variable {l r : Q}

def sample (Y : Word) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => Y i :: sample Y (i+1) n

@[simp] theorem size (Y : Word) (i n : Nat) : (sample Y i n).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [sample,ih]

theorem follow (dy : Digits 2 Y) (P : Nat → Q)
    (tr : ∀ j,i≤j → j<i+n → P (j+1)=hop (P j) (Y j)) :
    Path (P i) (sample Y i n) r ↔ P (i+n)=r ∧ ∀ j,i≤j → j<i+n → ok (P j) (Y j) := by
  induction n generalizing i with
  | zero => simp [sample,Path];omega
  | succ n ih =>
    rw [sample,Path,←tr i (by omega) (by omega),
      ih (i:=i+1) (fun j a b => tr _ (by omega) (by omega)),show i+1+n=i+(n+1) by omega]
    constructor
    · rintro ⟨_,a,b,c⟩
      refine ⟨b,fun j h l => ?_⟩
      by_cases e : j=i
      · subst j;exact a
      exact c _ (by omega) l
    rintro ⟨a,b⟩
    exact ⟨dy i,b _ (by omega) (by omega),a,fun j h l => b j (by omega) l⟩

def first : Word := fun i => i%2

theorem dig : Digits 2 first := fun i => Nat.mod_lt _ (by decide)
theorem prim : Primitive first 2 := by
  refine ⟨fun i => Nat.add_mod_right i 2,?_⟩
  intro t p;have k := p 0;unfold first at k;rw [Nat.zero_add] at k
  exact Nat.dvd_of_mod_eq_zero k

def turn (i : Nat) (a : Q) : Q :=
  if i%2=0 then a else (a.2.1,a.1,a.2.2.2,a.2.2.1)

@[simp] theorem back (i : Nat) (a : Q) : turn i (turn i a)=a := by
  unfold turn;split <;> rfl

def square (S : Nat → State) (v i : Nat) : Q :=
  turn i (S i,S (i+v),S (i+2*v),S (i+3*v))

theorem shrink (z : Nat) (s : State) : z<4 ∧ s=inc z ↔ z=s.val := by
  constructor
  · rintro ⟨h,rfl⟩;exact (Nat.mod_eq_of_lt h).symm
  rintro rfl
  exact ⟨s.isLt,Fin.ext (Nat.mod_eq_of_lt s.isLt).symm⟩

def Hit (S : Nat → State) (Y : Word) (i : Nat) :=
  go (first i) (Y i) (S i)=(S (i+1)).val

theorem chunk (odd : v%2=1) (p : Period Y v) (S : Nat → State) (i : Nat) :
    ok (square S v i) (Y i) ∧ square S v (i+1)=hop (square S v i) (Y i) ↔
    Hit S Y i ∧ Hit S Y (i+v) ∧ Hit S Y (i+2*v) ∧ Hit S Y (i+3*v) := by
  have a := p i
  have b : Y (i+2*v)=Y i := by rw [show i+2*v=i+v+v by omega,p,a]
  have h : Y (i+3*v)=Y i := by rw [show i+3*v=i+2*v+v by omega,p,b]
  unfold Hit first
  rw [a,b,h,show i+v+1=i+1+v by omega,show i+2*v+1=i+1+2*v by omega,
    show i+3*v+1=i+1+3*v by omega,←shrink,←shrink,←shrink,←shrink]
  unfold square turn
  by_cases e : i%2=0
  · rw [ite_eq_left e,ite_eq_right (by omega : ¬(i+1)%2=0),e,
      show (i+v)%2=1 by omega,show (i+2*v)%2=0 by omega,show (i+3*v)%2=1 by omega]
    simp only [ok,hop,Prod.mk.injEq,and_assoc,and_left_comm,and_comm]
  rw [ite_eq_right e,ite_eq_left (by omega : (i+1)%2=0),show i%2=1 by omega,
    show (i+v)%2=0 by omega,show (i+2*v)%2=1 by omega,show (i+3*v)%2=0 by omega]
  simp only [ok,hop,Prod.mk.injEq,and_assoc,and_left_comm,and_comm]

theorem grid (odd : v%2=1) (p : Period Y v) (S : Nat → State) :
    Reads first Y S (4*v) ↔ ∀ i,i<v →
      ok (square S v i) (Y i) ∧ square S v (i+1)=hop (square S v i) (Y i) := by
  simp only [chunk odd p]
  refine ⟨fun f i l => ⟨f _ (by omega),f _ (by omega),f _ (by omega),f _ (by omega)⟩,?_⟩
  intro f i l
  change Hit S Y i
  by_cases a : i<v
  · exact (f i a).1
  by_cases b : i<2*v
  · have h := (f (i-v) (by omega)).2.1
    rwa [Nat.sub_add_cancel (by omega)] at h
  by_cases c : i<3*v
  · have h := (f (i-2*v) (by omega)).2.2.1
    rwa [Nat.sub_add_cancel (by omega)] at h
  have h := (f (i-3*v) (by omega)).2.2.2
  rwa [Nat.sub_add_cancel (by omega)] at h

#print axioms grid
end Ribbon.Binary.Four
