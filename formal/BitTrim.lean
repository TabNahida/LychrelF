import BitThree

/-! The terminal test reads two complete words, then the striped
prefix a third time. Opposite phases require only a two-lap return. -/
namespace Ribbon.Binary.Limit
open Overlap Four Loop
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {n v i x s t r k : Nat} {Y : Word} {xs ys zs : List Nat}

def once (v : Nat) (xs : List Nat) (p : Nat) : Bool :=
  if v%2=0 then decide (feed 0 (after v p xs) xs<4)
  else decide (after v p xs=p)

def loop (v : Nat) (xs : List Nat) : Bool := [0,1,2,3].any (once v xs)

def frontier (v : Nat) (xs ys : List Nat) : Bool :=
  [0,1,2,3].any (fun p => feed 0 (after v p (xs++ys)) xs<4) && !loop v (xs++ys)

theorem anyState (f : Nat → Bool) :
    [0,1,2,3].any f=true ↔ ∃ p : State,f p=true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,l,h⟩;simp at l;exact ⟨⟨p,by omega⟩,h⟩
  rintro ⟨p,h⟩
  exact ⟨p,by simp;omega,h⟩

theorem circles (hv : 0<v) (b : BinaryWord v xs) :
    Allows v xs ↔ loop v xs=true := by
  unfold loop
  rw [anyState]
  by_cases e : v%2=0
  · simp only [once,e,ite_true,decide_eq_true_eq]
    constructor
    · rintro ⟨Y,dy,q,rfl,h⟩
      obtain ⟨p,t⟩ := passRule.mp ((evenCriterion hv e dy q).mp h)
      rw [←evenLap e dy q,show v*3=2*v+v by omega,beyond q] at t
      exact ⟨p,t⟩
    rintro ⟨p,t⟩
    by_cases g : Allows v xs
    · exact g
    exact (failThird hv e b g p t).elim
  rw [oddTest (by omega)]
  simp only [once,ite_eq_right e,decide_eq_true_eq]
  constructor
  · rintro ⟨_,p,s,u,w⟩
    exact ⟨p,by rw [after,show v%2=1 by omega,u,w]⟩
  rintro ⟨p,g⟩
  have l : feed 0 p xs<4 := startOk (show after v p xs<4 by rw [g];omega)
  unfold after at g
  rw [show v%2=1 by omega] at g
  exact ⟨b,p,⟨_,l⟩,rfl,g⟩

theorem filter (l : xs.length=r) (n : r+ys.length=v) (hv : 0<v) :
    Finite v (2*v+r) (xs++ys) ↔ BinaryWord v (xs++ys) ∧ frontier v xs ys=true := by
  rw [Finite,fitPieces l n hv,frontier,Bool.and_eq_true,anyState]
  simp only [decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨b,p⟩,h⟩
    rw [circles hv b] at h
    exact ⟨b,p,by simpa using h⟩
  rintro ⟨b,p,t⟩
  exact ⟨⟨b,p⟩,by rw [circles hv b,t];decide⟩

theorem feedDead (x : Nat) (xs : List Nat) : feed x 4 xs=4 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y w ih => rw [feed,dead _ _ (by decide : 4≤4),ih]

theorem seven (l : x<2) (t : i<2) (p : Nat) :
    feed x p (stripe i 7)=feed x p (stripe i 1) := by
  by_cases h : p<4
  · exact (show ∀ a b : Fin 2,∀ p : Fin 4,
      feed a p (stripe b 7)=feed a p (stripe b 1) by decide +kernel) ⟨_,l⟩ ⟨_,t⟩ ⟨_,h⟩
  rw [stripe,feed,dead _ _ (by omega : 4≤p),feedDead,stripe,feed,dead _ _ (by omega : 4≤p)]
  rfl

theorem trim6 (l : x<2) (t : i<2) (p n k : Nat) (h : 0<n) :
    feed x p (stripe i (n+6*k)++xs)=feed x p (stripe i n++xs) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a := n+6*k-1
    rw [←ih,show n+6*(k+1)=7+a by unfold a;omega,
      show n+6*k=1+a by unfold a;omega,stripeAppend t 7,stripeAppend t 1,
      List.append_assoc,List.append_assoc,feedJoin _ _ _ _ l,feedJoin (stripe i 1) _ _ _ l,
      stripeLength,stripeLength,seven l t,show (x+7)%2=(x+1)%2 by omega,
      show (i+7)%2=(i+1)%2 by omega]

theorem cut (l : i<2) (h : 0<r) (k : Nat) (ys : List Nat) :
    frontier v (stripe i (r+6*k)) ys=frontier v (stripe i r) ys := by
  have red (x : Nat) (l0 : x<2) (p) :
      feed x p (stripe i (r+6*k))=feed x p (stripe i r) := by
    simpa using trim6 (xs:=[]) l0 l p r k h
  have a (p) : after v p (stripe i (r+6*k)++ys)=after v p (stripe i r++ys) := by
    rw [after,after,trim6 (by decide : 0<2) l _ r k h,
        trim6 (by omega : v%2<2) l _ r k h]
  have c : once v (stripe i (r+6*k)++ys)=once v (stripe i r++ys) := by
    funext p
    unfold once
    simp only [a,trim6 (by decide : 0<2) l _ r k h]
  unfold frontier loop
  simp only [a,c,red 0 (by decide)]

#print axioms cut
end Ribbon.Binary.Limit
