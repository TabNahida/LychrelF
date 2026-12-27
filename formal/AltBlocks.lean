import AltTernary

/-! Six block formulas. Each extra copy reads eight high digits,
returning the two live states to their starting values. -/
namespace Ribbon.Farey.Alt
open AltCount
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

variable {x z a b n r : Nat} {p q h f g : State} {w : List Nat}

def test : List Nat → Nat → Nat → Nat → State → State → State → State → State → Bool
  | [],_,_,_,p,q,_,f,g => p==f && q==g
  | y::l,r,a,b,p,q,h,f,g =>
    if y<3 then
      match next y a p,next y b q,trial y a r h with
      | some P,some Q,some H => test l (r-1) b a P Q H f g
      | _,_,_ => false
    else false

theorem pass (e : test w r a b p q h f g=true) :
    w ∈ walks w.length r a b p q h f g := by
  induction w generalizing r a b p q h with
  | nil =>
    simp only [test,Bool.and_eq_true,beq_iff_eq] at e
    simp [walks,e.1,e.2]
  | cons y l ih =>
    rw [test] at e
    split at e
    · rename_i d
      rw [List.length_cons,walks,List.mem_flatMap]
      refine ⟨y,by simp;omega,?_⟩
      split at e
      · rename_i P Q H x z t
        rw [x,z,t]
        exact List.mem_map.mpr ⟨_,ih e,rfl⟩
      contradiction
    contradiction

def many (B S : List Nat) : Nat → List Nat
  | 0 => S
  | k+1 => B ++ many B S k

theorem size (B S : List Nat) (k : Nat) :
    (many B S k).length=B.length*k+S.length := by
  induction k with
  | zero => simp [many]
  | succ k ih => rw [many,List.length_append,ih,Nat.mul_succ];omega

structure Row where
  x : Nat
  z : Nat
  p : State
  q : State
  h : State
  block : List Nat
  suffix : List Nat

def Row.word (u : Row) (k : Nat) := many u.block u.suffix k
def Row.record (u : Row) (k : Nat) : Record := (u.x,u.z,u.word k)
def Row.run (u : Row) (r : Nat) (w : List Nat) :=
  test w r (2-u.x) (2-u.z) u.p u.q u.h u.q u.h

def Row.loop (u : Row) :=
  u.run (extra u.suffix.length) u.suffix=true ∧
  u.run 0 u.suffix=true ∧
  (∀ w,u.run (extra u.suffix.length) (u.block++w)=u.run 0 w) ∧
  (∀ w,u.run 0 (u.block++w)=u.run 0 w)

theorem Row.correct {u : Row} (e : u.loop) (k : Nat) :
    u.run (extra u.suffix.length) (u.word k)=true := by
  have s (n : Nat) : u.run 0 (u.word n)=true := by
    induction n with
    | zero => exact e.2.1
    | succ n ih => exact (e.2.2.2 _).trans ih
  cases k with
  | zero => exact e.1
  | succ k => exact (e.2.2.1 _).trans (s k)

theorem Row.inside {u : Row} (e : u.loop) (width : u.block.length=8)
    (pair : (u.x=0 ∧ u.z=1) ∨ (u.x=1 ∧ u.z=2)) (k : Nat) :
    u.record k ∈ ascendingList (8*k+u.suffix.length) := by
  have d := pass (Row.correct e k)
  have l : (u.word k).length=8*k+u.suffix.length := by rw [Row.word,size,width]
  have s : extra u.suffix.length=extra (8*k+u.suffix.length) := by
    unfold extra;rw [Nat.mul_add_mod]
  rw [l,s] at d
  have a : u.record k ∈ sectionAt (8*k+u.suffix.length) u.x u.z := by
    apply List.mem_map.mpr
    exact ⟨u.word k,List.mem_flatMap.mpr ⟨u.p,everyState _,List.mem_flatMap.mpr
      ⟨u.q,everyState _,List.mem_flatMap.mpr ⟨u.h,everyState _,d⟩⟩⟩,rfl⟩
  rw [ascendingList,List.mem_append,List.mem_append]
  rcases pair with ⟨g,h⟩|⟨g,h⟩
  · rw [g,h] at a;exact .inl (.inl a)
  rw [g,h] at a;exact .inr a

#print axioms Row.inside
end Ribbon.Farey.Alt
