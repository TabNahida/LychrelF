import DecimalAttained

/-!
A profile is determined by the common width and the common next term.
The counting bound is attained for every positive width.
-/
namespace DecimalAncestor
open Coded ImagePairs
set_option maxHeartbeats 1500000

theorem hasProfile (w : W) : ∃ z qs, Profile z qs w := by
  suffices ∀ n, ∀ v : W, v.length = n → ∃ z qs, Profile z qs v from this _ _ rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v len
    match n with
    | 0 =>
      obtain rfl := List.length_eq_zero_iff.mp len
      exact ⟨none,[],Profile.center⟩
    | 1 =>
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
      exact ⟨some b,[],Profile.center⟩
    | k+2 =>
      obtain ⟨x,y,u,rfl,l⟩ := peel len
      obtain ⟨z,q,p⟩ := ih k (by omega) u l
      exact ⟨z,(x.val+y.val)::q,Profile.shell x y p⟩

theorem profileWidth {z : Option D} {qs : List Nat} {w : W} (p : Profile z qs w) :
    w.length = span (middle z) qs := by
  induction p with
  | center => simp [span]
  | shell x y _ ih =>
    simp only [span,wrap,List.length_cons,List.length_append,List.length_nil] at *
    omega

theorem profileImage {z : Option D} {qs : List Nat} {w : W} (p : Profile z qs w) :
    mirrorSum w = image (middle z) qs := by
  induction p with
  | center => rfl
  | shell x y p ih => rw [ImagePairs.sum,profileWidth p,ih,image]

theorem sameProfile {z : Option D} {qs : List Nat} {w u : W} (p : Profile z qs w)
    (len : u.length = w.length) (img : mirrorSum u = mirrorSum w) : Profile z qs u := by
  induction p generalizing u with
  | center =>
    cases z with
    | none =>
      have a : u=[] := List.length_eq_zero_iff.mp len
      rw [a]
      exact Profile.center
    | some a =>
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
      simp only [middle,mirrorSum,List.reverse_singleton,one] at img
      have e : b=a := Fin.ext (by omega)
      rw [e]
      exact Profile.center
  | @shell q w x y p ih =>
    obtain ⟨a,b,v,rfl,l⟩ := peel (n:=w.length) (by rw [len];simp [wrap])
    rw [ImagePairs.sum,ImagePairs.sum,l] at img
    obtain ⟨e,m⟩ := ImagePairs.unique (by decide : 1 < 10) _ l rfl img
    rw [← e]
    exact Profile.shell a b (ih l m)

def maximum (n : Nat) :=
  if n%2 = 0 then boundEven (n/2) else boundOdd (n/2)

theorem formula (z : Option D) (q : List Nat) :
    maximum (span (middle z) q) = limit z q.length := by
  cases z with
  | none =>
    have he : span (middle none) q = 2*q.length := by simp [span,middle]
    rw [he,maximum,ite_eq_left (by omega),show 2*q.length/2=q.length by omega]
    rfl
  | some a =>
    have he : span (middle (some a)) q = 2*q.length+1 := by simp [span,middle]
    rw [he,maximum,ite_eq_right (by omega),show (2*q.length+1)/2=q.length by omega]
    rfl

theorem upperWords {n N : Nat} {ys : List W} (nd : ys.Nodup)
    (valid : ∀ y ∈ ys, y.length=n ∧ mirrorSum y=N ∧ Reached y) :
    ys.length ≤ maximum n := by
  cases ys with
  | nil => exact Nat.zero_le _
  | cons u us =>
    obtain ⟨l,h,_⟩ := valid u (by simp)
    obtain ⟨z,q,p⟩ := hasProfile u
    rw [← l,profileWidth p,formula]
    apply widthPreserving nd
    intro y i
    obtain ⟨a,b,c⟩ := valid y i
    exact ⟨sameProfile p (a.trans l.symm) (b.trans h.symm),c⟩

def Attained (n : Nat) :=
  ∃ (N : Nat) (ys : List W), ys.Nodup ∧ ys.length=maximum n ∧
    ∀ y ∈ ys, 0 < lead y ∧ y.length=n ∧ mirrorSum y=N ∧ Reached y

theorem realize {z : Option D} {k : Nat}
    (good : finish z (full (k+1)) = limit z (k+1)) :
    Attained (span (middle z) (exampleSums k)) := by
  have h := validExamples z k
  refine ⟨image (middle z) (exampleSums k),cover z (exampleSums k) .a,h.1,?_,?_⟩
  · rw [exampleSize,good,formula]
    simp [exampleSums]
  · intro y i
    obtain ⟨a,b,c⟩ := h.2 y i
    exact ⟨a,profileWidth b,profileImage b,c⟩

theorem attainEven (k : Nat) : Attained (2*(k+1)) := by
  cases k with
  | zero =>
    refine ⟨198,[[9,9]],by decide,by decide,?_⟩
    intro y i
    obtain rfl := List.mem_singleton.mp i
    exact ⟨by decide,rfl,by decide,[9,0],by decide,rfl,by decide⟩
  | succ k =>
    have h := realize (z:=none) (k:=k+1) (fullEven (by omega))
    simpa [exampleSums,span,middle] using h

theorem attainOdd (k : Nat) : Attained (2*k+1) := by
  cases k with
  | zero =>
    refine ⟨4,[[2]],by decide,by decide,?_⟩
    intro y i
    obtain rfl := List.mem_singleton.mp i
    exact ⟨by decide,rfl,by decide,[1],by decide,rfl,by decide⟩
  | succ k =>
    have h := fullOdd (k+1)
    by_cases a : (full (k+1)).fromOne ≤ (full (k+1)).fromZero
    · rw [Nat.max_eq_left a] at h
      have r := realize (z:=some 0) (k:=k) h
      simpa [exampleSums,span,middle] using r
    · rw [Nat.max_eq_right (by omega)] at h
      have r := realize (z:=some 1) (k:=k) h
      simpa [exampleSums,span,middle] using r

theorem attain {n : Nat} (h : 0 < n) : Attained n := by
  by_cases e : n%2 = 0
  · rw [show n=2*(n/2-1+1) by omega]
    exact attainEven _
  · rw [show n=2*(n/2)+1 by omega]
    exact attainOdd _

#print axioms upperWords
#print axioms attain
end DecimalAncestor
