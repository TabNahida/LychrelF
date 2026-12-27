import TenfoldGraph

/-! Both delays have the same syntax after replacing the two fixed
digit strings. Check the entire finite transition graph symbolically,
then parse a path of arbitrary length. -/
namespace Tenfold
open Shift PowerCuts PowerCuts.Strip
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

inductive Mode where
  | once
  | twice
  deriving DecidableEq

namespace Mode

def r : Mode → Nat
  | once => 0
  | twice => 1

def H : Mode → List Nat
  | once => [1,0]
  | twice => [1,1,3,5,0,4,5]

def L : Mode → List Nat
  | once => [8,9]
  | twice => [8,8,6,4,9,5,4]

/-- Terminal and continuing cuts in a run of nines. -/
def exit9 : Mode → List Cut
  | once => [⟨8,8,0,0,0,0⟩,⟨8,9,0,0,0,1⟩]
  | twice => [⟨8,8,1,1,0,0⟩,⟨8,9,1,1,0,1⟩]

def more9 : Mode → List Cut
  | once => [⟨9,8,0,0,1,0⟩,⟨9,9,0,0,1,1⟩]
  | twice => [⟨9,8,1,1,1,0⟩,⟨9,9,1,1,1,1⟩]

def loop (p : Mode) := p.exit9 ++ p.more9

def segment (r : Nat) (dest : List Cut) : List Nat → List Nat → Cut → Bool
  | [], [], s => dest.contains s
  | a::x, b::y, s =>
      !(s==E) && s.h==a && (live r s).all fun t => t.l==b && segment r dest x y t
  | _, _, _ => false

variable {p : Mode} {q : Nat} {s : Cut} {u v x y : List Nat} {dest : List Cut}

theorem consume (w : Path q s u v) (e : segment q dest x y s=true) :
    ∃ t a b, t∈dest ∧ u=x++a ∧ v=y++b ∧ Path q t a b ∧ a.length≤u.length := by
  induction x generalizing y u v s with
  | nil =>
    cases y with
    | nil => exact ⟨s,u,v,by simpa [segment] using e,rfl,rfl,w,Nat.le_refl _⟩
    | cons => simp [segment] at e
  | cons a x ih =>
    cases y with
    | nil => simp [segment] at e
    | cons b y =>
      simp only [segment,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,
        beq_eq_false_iff_ne,List.all_eq_true] at e
      obtain ⟨t,u',v',m,rfl,rfl,r⟩ := peel w e.1.1
      obtain ⟨l,h⟩ := e.2 t m
      obtain ⟨z,g,k,f,rfl,rfl,i,_⟩ := ih r h
      exact ⟨z,g,k,f,by simp [e.1.2],by simp [l],i,by simp; omega⟩

theorem entry (i : s=A ∨ s=F) :
    segment p.r p.loop p.H p.L.reverse s=true := by
  rcases i with rfl|rfl <;> cases p <;> decide +kernel

theorem tail (i : s∈p.exit9) :
    segment p.r [E,F] p.L p.H.reverse s=true := by
  cases p <;> simp [exit9] at i <;> rcases i with rfl|rfl <;> decide +kernel

theorem run9 (i : s∈p.more9) :
    segment p.r p.loop [9] [9] s=true := by
  cases p <;> simp [more9] at i <;> rcases i with rfl|rfl <;> decide +kernel

theorem zeros (i : s=E ∨ s=G) :
    s.h=0 ∧ ∀ t∈live p.r s, t.l=0 ∧ (t=A ∨ t=G) := by
  have z : s.h=0 ∧ (live p.r s).all (fun t => t.l==0 && (t==A || t==G))=true := by
    rcases i with rfl|rfl <;> cases p <;> decide +kernel
  simpa using z

theorem consume9 (w : Path p.r s u v) (i : s∈p.loop) :
    ∃ k t a b, t∈p.exit9 ∧ u=RadixShift.run 10 k ++ a ∧
      v=RadixShift.run 10 k ++ b ∧ Path p.r t a b := by
  induction u generalizing s v with
  | nil =>
    rcases List.mem_append.mp i with h|h
    · exact ⟨0,s,[],v,h,rfl,rfl,w⟩
    · obtain ⟨_,_,_,_,j,_⟩ := consume w (run9 h)
      simp at j
  | cons a u ih =>
    rcases List.mem_append.mp i with h|h
    · exact ⟨0,s,_,_,h,rfl,rfl,w⟩
    · obtain ⟨t,c,d,j,r,z,q,_⟩ := consume w (run9 h)
      simp at r z
      obtain ⟨rfl,rfl⟩ := r
      obtain ⟨k,t,x,y,j,ex,ey,e⟩ := ih q j
      exact ⟨k+1,t,x,y,j,by rw [ex];rfl,by rw [z,ey];rfl,e⟩

theorem consume0 (w : Path p.r s u v) (i : s=E ∨ s=G) :
    (u=[] ∧ v=[]) ∨
      ∃ k a b, u=blank k ++ a ∧ v=blank k ++ b ∧ Path p.r A a b := by
  induction w with
  | stop => exact Or.inl ⟨rfl,rfl⟩
  | @go s t x y h w ih =>
    have j : t∈live p.r s := List.mem_filter.mpr ⟨h.member,possible w _⟩
    obtain ⟨e,f⟩ := zeros i (p:=p)
    obtain ⟨d,q⟩ := f t j
    right
    rcases q with rfl|rfl
    · exact ⟨1,x,y,by rw [e]; rfl,by rw [d];rfl,w⟩
    rcases ih (Or.inr rfl) with ⟨rfl,rfl⟩|⟨k,a,b,l,z,v⟩
    · cases w
    exact ⟨k+1,a,b,by rw [l,e];rfl,by rw [z,d];rfl,v⟩

end Mode
end Tenfold
