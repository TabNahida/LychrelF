import BitCounting

/-! Fix the low phase 01. A high word can have any period, including
a proper divisor of the supplied length. Locations use ordinary integers. -/
namespace Ribbon.Binary.Loop
open Overlap Farey Farey.AltCount Four
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
variable {n v i x s t : Nat} {Y : Word} {xs : List Nat}

def Allows (v : Nat) (xs : List Nat) :=
  ∃ Y, Digits 2 Y ∧ Period Y v ∧ sample Y 0 v=xs ∧ ∀ n,Located first Y n

def BinaryWord (v : Nat) (xs : List Nat) := xs.length=v ∧ ∀ y ∈ xs,y<2

theorem sampled (dy : Digits 2 Y) : BinaryWord v (sample Y 0 v) := by
  refine ⟨size _ _ _,?_⟩
  intro y h
  obtain ⟨i,e,rfl⟩ := List.getElem_of_mem h
  rw [letters]
  apply dy

theorem spell (hv : 0<v) (b : BinaryWord v xs) :
    Digits 2 (repeatList xs) ∧ Period (repeatList xs) v ∧ sample (repeatList xs) 0 v=xs := by
  obtain ⟨e,p⟩ := b
  have q : Period (repeatList xs) v := by
    intro j;unfold repeatList;rw [e,Nat.add_mod_right]
  refine ⟨?_,q,?_⟩
  · intro j
    have l : j%v<xs.length := by rw [e];exact Nat.mod_lt j hv
    rw [←periodic_mod q j,repeatSmall l]
    exact p _ (List.getElem_mem l)
  apply List.ext_getElem (by simp [e])
  intro i _ b
  rw [letters,Nat.zero_add,repeatSmall b]

def feed (x s : Nat) : List Nat → Nat
  | [] => s
  | y::w => feed (1-x) (go x y s) w

def crawl (Y : Word) (s : Nat) : Nat → Nat
  | 0 => s
  | i+1 => go (first i) (Y i) (crawl Y s i)

theorem dead (x y : Nat) (h : 4≤s) : go x y s=4 := by
  unfold go
  split <;> split <;> dsimp only <;> rw [List.getElem?_eq_none (by simp;omega)] <;> rfl

theorem alive (a : crawl Y s n<4) (le : i≤n) : crawl Y s i<4 := by
  induction n with
  | zero => rw [show i=0 by omega];exact a
  | succ n ih =>
    by_cases h : i=n+1
    · rwa [h]
    apply ih _ (by omega)
    by_cases e : crawl Y s n<4
    · exact e
    rw [crawl,dead _ _ (by omega : 4≤crawl Y s n)] at a;omega

theorem located (dy : Digits 2 Y) :
    Located first Y n ↔ ∃ s,crawl Y s n<4 := by
  rw [locations dig dy]
  constructor
  · rintro ⟨c,d,h⟩
    let S := fun i => packed (c i) (d i)
    have t : Reads first Y S n := readSegment dig dy h
    have a (i) (l : i≤n) : crawl Y (S 0) i=(S i).val := by
      induction i with
      | zero => rfl
      | succ i ih => rw [crawl,ih (by omega),t i l]
    exact ⟨_,by rw [a n (by omega)];exact Fin.isLt _⟩
  rintro ⟨s,h⟩
  let S := fun i => inc (crawl Y s i)
  have r (i) (l : i≤n) : (S i).val=crawl Y s i := Nat.mod_eq_of_lt (alive h l)
  have t : Reads first Y S n := by
    intro i hi
    rw [r i (by omega),r _ hi];rfl
  exact ⟨_,_,toSegment dy t⟩

theorem resume (Y : Word) (s i v) :
    crawl Y s (i+v)=feed (first i) (crawl Y s i) (sample Y i v) := by
  induction v generalizing i with
  | zero => rfl
  | succ v ih =>
    rw [show i+(v+1)=i+1+v by omega,ih,sample,feed,
        show first (i+1)=1-first i by unfold Four.first;omega,crawl]

theorem sameSample (p : Period Y v) (j i n : Nat) :
    sample Y (j+v*i) n=sample Y j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [sample,sample,Window.congruent p,show j+v*i+1=j+1+v*i by omega,ih]

theorem lap (p : Period Y v) (s i : Nat) :
    crawl Y s (v*(i+1))=feed ((v%2)*(i%2)) (crawl Y s (v*i)) (sample Y 0 v) := by
  have z := sameSample p 0 i v
  rw [Nat.zero_add] at z
  rw [Nat.mul_succ,resume,z]
  congr 1
  unfold Four.first
  rw [Nat.mul_mod,Nat.mod_eq_of_lt (by
    rcases (show v%2=0 ∨ v%2=1 by omega) with e|e <;> rw [e] <;> simp <;> omega)]

theorem longEnough (hv : 0<v) (dy : Digits 2 Y)
    (a : ∀ i,crawl Y s (v*i)<4) : ∀ n,Located first Y n := by
  intro n
  exact (located dy).mpr ⟨s,alive (a n) (by simpa using Nat.mul_le_mul_right n hv)⟩

#print axioms located
#print axioms lap
end Ribbon.Binary.Loop
