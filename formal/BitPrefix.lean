import BitOrders

/-! Largest finite alignments in the lengths for which repeatable
words also exist. First read two full high blocks and a partial third. -/
namespace Ribbon.Binary.Limit
open Overlap Farey Four Loop
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {n v i x s t r k : Nat} {Y : Word} {xs ys zs : List Nat}

def Fits (v n : Nat) (xs : List Nat) :=
  ∃ Y,Digits 2 Y ∧ Period Y v ∧ sample Y 0 v=xs ∧ Located Four.first Y n

def Finite (v n : Nat) (xs : List Nat) := Fits v n xs ∧ ¬Allows v xs

theorem shorter (le : i≤n) (f : Finite v n xs) : Finite v i xs := by
  obtain ⟨⟨Y,dy,p,rfl,h⟩,d⟩ := f
  obtain ⟨s,a⟩ := (located dy).mp h
  exact ⟨⟨Y,dy,p,rfl,(located dy).mpr ⟨s,alive a le⟩⟩,d⟩

theorem feedJoin (xs ys : List Nat) (x s : Nat) (l : x<2) :
    feed x s (xs++ys)=feed ((x+xs.length)%2) (feed x s xs) ys := by
  induction xs generalizing x s with
  | nil => rw [List.nil_append,feed,List.length_nil,Nat.add_zero,Nat.mod_eq_of_lt l]
  | cons y w ih =>
    rw [List.cons_append,feed,feed,ih _ _ (by omega),List.length_cons,
      show (1-x+w.length)%2=(x+(w.length+1))%2 by omega]

theorem feedBound (l : x<2) (a : s≤4) (b : ∀ y ∈ xs,y<2) : feed x s xs≤4 := by
  induction xs generalizing x s with
  | nil => exact a
  | cons y w ih =>
    have z : ∀ p : Fin 5,∀ u v : Fin 2,go u v p≤4 := by decide +kernel
    exact ih (by omega) (z ⟨_,by omega⟩ ⟨_,l⟩ ⟨y,b _ (by simp)⟩) (fun t e => b _ (by simp [e]))

theorem killed (x : Nat) (h : 4≤s) : 4≤feed x s xs := by
  induction xs generalizing x s with
  | nil => exact h
  | cons y w ih =>
    rw [feed,dead _ _ h]
    exact ih _ (by omega)

theorem startOk (h : feed x s xs<4) : s<4 := by
  by_cases e : s<4
  · exact e
  exact (Nat.not_le_of_lt h (killed x (by omega))).elim

def after (v s : Nat) (xs : List Nat) := feed (v%2) (feed 0 s xs) xs

theorem beyond (p : Period Y v) (s r : Nat) :
    crawl Y s (2*v+r)=feed 0 (after v s (sample Y 0 v)) (sample Y 0 r) := by
  have a := lap p s 0
  have b := lap p s 1
  have c := sameSample p 0 2 r
  simp only [Nat.zero_add,Nat.mul_one,Nat.mul_zero,Nat.zero_mod,crawl,
    show 1%2=1 by decide,show v*(1+1)=2*v by omega] at a b c
  rw [resume,show Four.first (2*v)=0 by unfold Four.first;omega,b,c,a];rfl

theorem takePrefix (Y : Word) (l : r≤v) :
    (sample Y 0 v).take r=sample Y 0 r := by
  apply List.ext_getElem (by simp [l])
  intro i _ _
  rw [List.getElem_take,letters,letters]

theorem fit (hv : 0<v) (l : r≤v) :
    Fits v (2*v+r) xs ↔ BinaryWord v xs ∧
      ∃ p : State,feed 0 (after v p xs) (xs.take r)<4 := by
  constructor
  · rintro ⟨Y,dy,q,rfl,h⟩
    obtain ⟨s,a⟩ := (located dy).mp h
    have z : s<4 := alive a (Nat.zero_le _)
    rw [beyond q] at a
    exact ⟨sampled dy,⟨s,z⟩,by rwa [takePrefix _ l]⟩
  rintro ⟨b,p,a⟩
  obtain ⟨dy,q,e⟩ := spell hv b
  rw [←e,takePrefix _ l] at a
  exact ⟨_,dy,q,e,(located dy).mpr ⟨p,by rwa [beyond q]⟩⟩

theorem fitPieces (l : xs.length=r) (n : r+ys.length=v) (hv : 0<v) :
    Fits v (2*v+r) (xs++ys) ↔ BinaryWord v (xs++ys) ∧
      ∃ p : State,feed 0 (after v p (xs++ys)) xs<4 := by
  rw [fit hv (by omega),←l,List.take_left]

#print axioms fitPieces
end Ribbon.Binary.Limit
