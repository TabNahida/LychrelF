import DecimalRiseBound

/-!
Examples for the shorter-predecessor bound. The leading sum 5
sets up the two choices. Every further sum is 9 and interchanges
the values 4 and 5 of the adjusted leading digit.
-/
namespace DecimalAncestor.Rise
open Coded ImagePairs
set_option maxHeartbeats 1000000

def Real (s : Cut) (x : D) (w : W) :=
  ∃ v z : W, w=x::v ∧ 0 < lead z ∧ z.length=v.length ∧
    mirrorSum z+s.lo=s.hi*10^v.length+value v

theorem tail {s : Cut} {x : D} {w : W} (h : Real s x w) : Tail s x w := by
  obtain ⟨v,z,rfl,_,l,e⟩ := h
  exact ⟨v,rfl,z,l,e⟩

def Tree (s : Cut) (x : D) (z : Option D) (q : List Nat) (ys : List W) :=
  ys.Nodup ∧ ∀ y ∈ ys, Profile z q y ∧ Real s x y

def Fan (s : Cut) (x : D) (z : Option D) (q : List Nat) (n : Nat) :=
  ∃ ys : List W, ys.length=n ∧ Tree s x z q ys

def Side (s : Cut) (x : D) (p : Nat) := x.val+s.lo=p+s.hi
def Next (s : Cut) (x : D) (p v h : Nat) (t : Cut) (a b : D) :=
  t.hi=h ∧ t.lo=s.hi ∧ Side t a v ∧ x.val+b.val=p+v ∧
  Column s t (v+9*s.hi) a.val b.val

theorem makeNext {s : Cut} {x : D} {p v : Nat} (side : Side s x p)
    (range : 4 ≤ v ∧ v ≤ 5) {h : Nat} (bound : h≤1) :
    ∃ t a b, Next s x p v h t a b := by
  obtain ⟨t,hi,lo⟩ := make bound s.bits.1
  have := s.bits
  let a : D := ⟨v+h-s.hi,by omega⟩
  let b : D := ⟨v+s.lo-s.hi,by omega⟩
  refine ⟨t,a,b,hi,lo,?_,?_,?_⟩
  · dsimp [Side,a]; omega
  · dsimp [b]; unfold Side at side;omega
  · dsimp [Column,a,b];omega

theorem attach {s t : Cut} {x a b : D} {p v h : Nat} {w : W}
    (e : Next s x p v h t a b) (pos : 0 < v) (r : Tail t a w) :
    Real s x (wrap x w b) := by
  obtain ⟨u,rfl,arr⟩ := r
  obtain ⟨z,len,eq,start⟩ := buildStep e.2.2.2.2 arr
  exact ⟨wrap a u b,z,rfl,start (by omega),len,eq⟩

theorem lift {s t : Cut} {x a b : D} {p v h : Nat} {qs : List Nat} {z : Option D}
    {ys : List W} (e : Next s x p v h t a b) (pos : 0 < v)
    (tr : Tree t a z qs ys) : Tree s x z ((p+v)::qs) (sides x b ys) := by
  refine ⟨distinct _ _ tr.1,?_⟩
  intro y i
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp i
  obtain ⟨pr,r⟩ := tr.2 w m
  rw [← e.2.2.2.1]
  exact ⟨Profile.shell x b pr,attach e pos (tail r)⟩

theorem lastMiddle {s : Cut} {x : D} {p v : Nat} (side : Side s x p)
    (range : 4 ≤ v ∧ v ≤ 5) :
    Fan s x (some (dig v)) [p+v] 1 := by
  obtain ⟨t,a,b,e⟩ := makeNext side range s.bits.1
  have ae : a=dig v := by
    have := e.2.2.1
    unfold Side at this
    have := e.1
    have := e.2.1
    apply Fin.ext; dsimp [dig];omega
  have eq : accepts none t := by simp [accepts,e.1,e.2.1]
  have r : Tail t a [a] := ⟨[],rfl,(fits t none).mpr eq⟩
  refine ⟨[wrap x [a] b],rfl,by simp,?_⟩
  intro w i
  obtain rfl := List.mem_singleton.mp i
  rw [← e.2.2.2.1,← ae]
  exact ⟨Profile.shell x b Profile.center,attach e (by omega) r⟩

theorem lastPlain {s : Cut} {x : D} {p : Nat} (side : Side s x p)
    (range : 4 ≤ p ∧ p ≤ 5) (bit : s.hi=5-p) :
    Fan s x none [9] 1 := by
  have := s.bits
  unfold Side at side
  let b : D := ⟨9-x.val,by omega⟩
  let z : D := ⟨2+5*s.hi,by omega⟩
  have sum : x.val+b.val=9 := by dsimp [b];omega
  refine ⟨[[x,b]],rfl,by simp,?_⟩
  intro w i
  obtain rfl := List.mem_singleton.mp i
  refine ⟨?_,[b],[z],rfl,?_,rfl,?_⟩
  · rw [←sum]; exact Profile.shell x b Profile.center
  · change 0 < 2+5*s.hi;omega
  · simp only [mirrorSum,List.reverse_singleton,one,List.length_singleton,Nat.pow_one]
    dsimp only [z,b];omega

#print axioms lastPlain
#print axioms lastMiddle
end DecimalAncestor.Rise
