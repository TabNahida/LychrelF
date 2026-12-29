import CodeReal

namespace DecimalCoding
open DecimalStrip (Gate Cell O W cut factor ten)
open DecimalSignal (neutral)
open Middle (pair next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 131072
variable {n m x y j i k t w b d q r p h l a u : Nat} {s : Gate}

/-- The left gate and the current input and output sums at each column. -/
def Line (d : Nat) : Gate → List Nat → List Nat → Prop
  | g,[],[] => g.good d
  | g,x::xs,y::ys => g.good d ∧ ∃ s : Gate, ∃ h l,
      Cell d g s x h l ∧ y=h+l ∧ Line d s xs ys
  | _,_,_ => False

def passes (b : Nat) : List Nat → Nat
  | [] => b
  | x::xs => (x+passes b xs)/10

def gateAfter (d b : Nat) (g : Gate) (x : Nat) (xs : List Nat) : Gate :=
  let bit := passes b xs
  ⟨if d=1 then 1-bit else (x+bit)%10+1-bit,(x+g.c)/10⟩

def make (d b : Nat) : Gate → List Nat → Option (List Nat)
  | g,[] => if g.a≤d ∧ g.c≤1 then some [] else none
  | g,x::xs =>
    let s := gateAfter d b g x xs
    let h := (x+10*g.a-9-s.a)/d
    let l := (x+g.c)%10
    if g.a≤d ∧ g.c≤1 ∧ x≤18 ∧ h≤9 ∧ x+10*g.a=d*h+s.a+9 ∧ x+g.c=l+10*s.c then
      (make d b s xs).map fun ys => (h+l)::ys
    else none

theorem make_ok {xs ys : List Nat} (v : make d b s xs=some ys) :
    Line d s xs ys ∧ ys.length=xs.length := by
  induction xs generalizing s ys with
  | nil =>
    rw [make] at v
    split at v
    · rename_i k
      cases v
      exact ⟨k,rfl⟩
    contradiction
  | cons q qs ih =>
    simp only [make] at v
    split at v
    · rename_i m
      cases e : make d b (gateAfter d b s q qs) qs with
      | none => simp only [e,Option.map_none] at v; contradiction
      | some out =>
        simp only [e,Option.map_some,Option.some.injEq] at v
        subst ys
        have a := ih e
        rw [Line]
        obtain ⟨l,u,h,k,r,j⟩ := m
        refine ⟨⟨⟨l,u⟩,_,_,_,⟨h,k,?_,r,j⟩,rfl,a.1⟩,?_⟩
        · omega
        simp only [List.length_cons,a.2]
    contradiction

/-- A first sum avoiding nine, plus any number of inner columns. -/
def Edge (d c a : Nat) : List Nat → List Nat → Prop
  | x::xs,y::ys => ∃ s : Gate, ∃ h l,
      c=side x ∧ x≠9 ∧ y≠9 ∧
      Cell d (neutral d c) s x h l ∧ y=h+l ∧
      a=delta d s ∧ Line d s xs ys
  | _,_ => False

theorem one {xs ys : List Nat}
    (v : make d b (neutral d x) (q::xs)=some ys)
    (B : x=side q) (u : q≠9) (w : ys.headD 9≠9)
    (z : a=delta d (gateAfter d b (neutral d x) q xs)) :
    Edge d x a (q::xs) ys := by
  simp only [make] at v
  split at v
  · rename_i f
    cases e : make d b (gateAfter d b (neutral d x) q xs) xs with
    | none => simp only [e,Option.map_none] at v; contradiction
    | some out =>
      simp only [e,Option.map_some,Option.some.injEq] at v
      subst ys
      obtain ⟨_,_,p,m,r,i⟩ := f
      rw [Edge]
      exact ⟨_,_,_,B,u,w,⟨p,m,by omega,r,i⟩,rfl,z,(make_ok e).1⟩
  contradiction

end DecimalCoding
