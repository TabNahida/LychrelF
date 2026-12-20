/- Decimal reverse-and-add. A group has three ordinary phases followed by
   one overflow. Original low/high carries are stored at the outer cut.
   The final high entry is the delayed high digit minus the carry plus one. -/
namespace FourPhase

structure Cut where
  c₀ : Nat
  h₀ : Nat
  c₁ : Nat
  h₁ : Nat
  c₂ : Nat
  h₂ : Nat
  c₃ : Nat
  w : Nat
deriving DecidableEq, Repr

def outside : Cut := ⟨0,0,0,0,0,0,0,1⟩
def three : Cut := ⟨0,0,1,1,0,0,1,3⟩
def six : Cut := ⟨1,1,0,0,1,1,0,7⟩

/-- One ordinary step. q and t are the old and new opposite digit sums.
    c,C are the low carries, H,h the high carries, in order of propagation. -/
def Same (c h C H q t : Nat) : Prop :=
  c ≤ 1 ∧ h ≤ 1 ∧ q ≤ 18 ∧ ∃ x y : Nat, x < 10 ∧ y < 10 ∧
    q+c = 10*C+x ∧ q+H = 10*h+y ∧ t = x+y

/-- On overflow the high output is delayed by one radial position. -/
def Last (c w C W q t : Nat) : Prop :=
  c ≤ 1 ∧ q ≤ 18 ∧ ∃ h x y : Nat, h ≤ 1 ∧ x < 10 ∧ y < 10 ∧
    q+c = 10*C+x ∧ q+1 = W+10*h ∧ y+1 = w+h ∧ t = x+y

def Block (o i : Cut) (q r : Nat) : Prop :=
  ∃ a b d : Nat, Same o.c₀ o.h₀ i.c₀ i.h₀ q a ∧
    Same o.c₁ o.h₁ i.c₁ i.h₁ a b ∧ Same o.c₂ o.h₂ i.c₂ i.h₂ b d ∧
    Last o.c₃ o.w i.c₃ i.w d r

structure Part where
  q : Nat
  c : Nat
  h : Nat
deriving Repr

def prior (C H t : Nat) : List Part := [0,1].filterMap fun h =>
  let v := t+10*(C+h)-H
  let q := v/2
  let c := v%2
  if q ≤ 18 ∧ 10*C ≤ q+c ∧ q+c < 10*C+10 ∧ 10*h ≤ q+H ∧ q+H < 10*h+10
    ∧ 2*q+c+H = t+10*(C+h) then some ⟨q,c,h⟩ else none

theorem bit {h : Nat} (b : h ≤ 1) : h ∈ [0,1] := by simp; omega

theorem prior_ok {c h C H q t : Nat} (s : Same c h C H q t) :
    ⟨q,c,h⟩ ∈ prior C H t := by
  obtain ⟨lc,lh,lq,x,y,lx,ly,lo,hi,su⟩ := s
  refine List.mem_filterMap.mpr ⟨h,bit lh,?_⟩
  dsimp only
  rw [show (t+10*(C+h)-H)/2 = q by omega, show (t+10*(C+h)-H)%2 = c by omega]
  rw [ite_eq_left (by omega)]

structure EndRow where
  q : Nat
  c : Nat
  w : Nat
  r : Nat
deriving Repr

def endings (C W : Nat) : List EndRow := [0,1].flatMap fun h =>
  [0,1].flatMap fun c =>
    let q := W + 10*h - 1
    let x := q+c-10*C
    if q ≤ 18 ∧ q+1 = W+10*h ∧ x < 10 ∧ q+c = 10*C+x then
      (List.range 10).map fun y => ⟨q,c,y+1-h,x+y⟩
    else []

theorem last_ok {c w C W q t : Nat} (s : Last c w C W q t) :
    ⟨q,c,w,t⟩ ∈ endings C W := by
  obtain ⟨lc,lq,h,x,y,lh,lx,ly,lo,hi,z,su⟩ := s
  refine List.mem_flatMap.mpr ⟨h,bit lh,List.mem_flatMap.mpr ⟨c,bit lc,?_⟩⟩
  dsimp only
  rw [show W + 10*h - 1 = q by omega,show q+c-10*C = x by omega,ite_eq_left (by omega)]
  refine List.mem_map.mpr ⟨y,List.mem_range.mpr ly,?_⟩
  rw [show y+1-h = w by omega,su]

structure Link where
  a : Nat
  b : Nat
  cut : Cut
deriving Repr

/-- Invert each of the four columns, returning all legal outer labels. -/
def invert (i : Cut) : List Link := (endings i.c₃ i.w).flatMap fun e =>
  (prior i.c₂ i.h₂ e.q).flatMap fun t =>
    (prior i.c₁ i.h₁ t.q).flatMap fun s =>
      (prior i.c₀ i.h₀ s.q).map fun r =>
        ⟨r.q,e.r,⟨r.c,r.h,s.c,s.h,t.c,t.h,e.c,e.w⟩⟩

theorem invert_complete {o i : Cut} {a b : Nat} (p : Block o i a b) :
    ⟨a,b,o⟩ ∈ invert i := by
  obtain ⟨_,_,_,r,s,t,e⟩ := p
  exact List.mem_flatMap.mpr ⟨_,last_ok e,List.mem_flatMap.mpr ⟨_,prior_ok t,
    List.mem_flatMap.mpr ⟨_,prior_ok s,List.mem_map.mpr ⟨_,prior_ok r,rfl⟩⟩⟩⟩

#print axioms FourPhase.invert_complete
end FourPhase
