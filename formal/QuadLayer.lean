import QuadGate

/-! Removing equal prefixes of opposite sums from consecutive samples. -/
namespace Quaternary
open Coded
set_option maxHeartbeats 4000000
variable {x y z u v : Tape} {a f i j : Digit} {k m n t : Nat}

variable {p q : Gate} {w : Nat → Tape} {s r : Nat}
def core (x : Tape) := x.tail.dropLast

theorem corePair (a : Digit) (x : Tape) (b : Digit) : core (frame a x b)=x := by
  simp [core,frame]

def Head (s : Nat) (x : Tape) := ∃ a u b, x=frame a u b ∧ a.val+b.val=s

theorem Head.eq (h : Head s (frame i x j)) : i.val+j.val=s := by
  obtain ⟨_,_,_,e,g⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := frameInj e
  exact g

theorem Head.length (h : Head s x) : x.length=(core x).length+2 := by
  obtain ⟨a,u,b,rfl,_⟩ := h
  rw [frameLen,corePair]

theorem Head.exclusive (v : Head s x) (u : Head r x) : s=r := by
  obtain ⟨_,_,_,rfl,rfl⟩ := v
  exact u.eq

theorem Head.move (a : Head s x) (h : Step p x y) :
    ∃ t q, (t,q) ∈ moves p s ∧ Head t y ∧
      Step q (core x) (core y) ∧ ∃ d, y=frame p.z (core y) d := by
  obtain ⟨i,u,j,rfl,rfl⟩ := a
  obtain ⟨o,d,q,rfl,g,e⟩ := h.split
  rw [corePair,corePair]
  exact ⟨_,q,e,⟨_,_,_,rfl,rfl⟩,g,d,rfl⟩

def Strip : Nat → Tape → Tape
  | 0,x => x
  | n+1,x => Strip n (core x)

def Tag : List Nat → Tape → Prop
  | [], _ => True
  | r::rs, x => Head r x ∧ Tag rs (core x)

def exits (p : Gate) : List Nat → List Gate
  | [] => [p]
  | s::ss => (moves p s).flatMap fun e =>
      if e.1=s then exits e.2 ss else []

theorem matching {ss : List Nat} (a : Tag ss x) (b : Tag ss y) (h : Step p x y) :
    ∃ q, q ∈ exits p ss ∧ Step q (Strip ss.length x) (Strip ss.length y) := by
  induction ss generalizing x y p with
  | nil => exact ⟨p,List.mem_cons_self,h⟩
  | cons s ss ih =>
    rw [Tag] at a b
    obtain ⟨t,k,r,m,d,_⟩ := a.1.move h
    have eq := m.exclusive b.1
    obtain ⟨q,l,z⟩ := ih a.2 b.2 d
    refine ⟨q,List.mem_flatMap.mpr ⟨(t,k),r,?_⟩,z⟩
    simpa [eq] using l

def Endless (p : Gate) (x : Tape) :=
  ∃ w : Nat → Tape, w 0=x ∧ ∀ i, Step p (w i) (w (i+1))

theorem future (h : ∀ i, Step p (w i) (w (i+1))) (i : Nat) : Endless p (w i) :=
  ⟨fun j => w (i+j),rfl,fun j => h (i+j)⟩

theorem Endless.pop (a : Endless p x) : ∃ y, Step p x y ∧ Endless p y := by
  obtain ⟨w,rfl,h⟩ := a
  exact ⟨_,h 0,future h 1⟩

theorem next3 (hp : p=G ∨ p=J) (a : Head 3 x) (h : Step p x y) :
    Head 3 y ∧ Step p (core x) (core y) := by
  obtain ⟨t,q,r,m,d,_⟩ := a.move h
  have eq : moves p 3=[(3,p)] := by rcases hp with rfl|rfl <;> decide
  rw [eq,List.mem_singleton] at r
  cases r
  exact ⟨m,d⟩

theorem strip3 (hp : p=G ∨ p=J) (a : Head 3 x) (live : Endless p x) :
    Endless p (core x) := by
  obtain ⟨w,rfl,h⟩ := live
  have l (i : Nat) : Head 3 (w i) := by
    induction i with
    | zero => exact a
    | succ i ih => exact (next3 hp ih (h i)).1
  exact ⟨fun i => core (w i),rfl,fun i => (next3 hp (l i) (h i)).2⟩

theorem shortest {x : Tape} (a : Endless p x) :
    ∃ y, Endless p y ∧ ∀ z, Endless p z → y.length≤z.length := by
  by_cases h : ∀ z, Endless p z → x.length≤z.length
  · exact ⟨x,a,h⟩
  · obtain ⟨z,e⟩ := Classical.not_forall.mp h
    have l : z.length<x.length := by
      by_cases v : z.length<x.length
      · exact v
      · exact False.elim (e (fun _ => by omega))
    have ez : Endless p z := Classical.byContradiction fun b => e (fun c => False.elim (b c))
    exact shortest ez
termination_by x.length

end Quaternary
