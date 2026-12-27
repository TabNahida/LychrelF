import PalSyntax

/-! Characterization among all positive binary palindromes, with
pairwise disjoint trajectories at each fixed width. -/
namespace TriplePal
open PowerBases Coded Ordinary PowerCuts PowerCuts.Strip RadixShift
set_option maxHeartbeats 1900000
variable {x y : Nat} {l k : List Nat}

theorem expansion (p : 0 < y) :
    ∃ w : List Nat, allowed 2 w ∧ 0 < w.head?.getD 0 ∧ read w=y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases h : y < 2
    · exact ⟨[1],by simp [allowed],by decide,by change 1=y; omega⟩
    obtain ⟨w,a,f,e⟩ := ih (y/2) (Nat.div_lt_self p two) (by omega)
    refine ⟨w++[y%2],(joint.mpr ⟨a,by simp [allowed]; omega⟩),?_,?_⟩
    · cases w <;> simp_all
    · unfold read at e ⊢
      rw [readAppend,e]
      simp [PowerBases.read]
      omega

theorem lower {w : List Nat} (h : 0 < w.head?.getD 0) : 2^w.length ≤ 2*read w := by
  cases w with
  | nil => simp at h
  | cons a l =>
    simp at h
    have q := Nat.mul_le_mul_right (2^l.length) h
    unfold read
    rw [List.length_cons,Nat.pow_succ,PowerBases.read]
    omega

theorem sizes (a : allowed 2 l) (f : 0 < l.head?.getD 0)
    (b : allowed 2 k) (g : 0 < k.head?.getD 0)
    (three : read k = 3*read l) (five : read k.reverse = 5*read l) :
    l.length+2=k.length := by
  have i := limitRead a
  have j := lower f
  have m := lower g
  have n := limitRead (x:=k.reverse) (by simpa [allowed] using b)
  rw [List.length_reverse] at n
  by_cases small : k.length ≤ l.length+1
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) small
    rw [Nat.pow_succ] at this
    omega
  by_cases big : l.length+3 ≤ k.length
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) big
    rw [Nat.pow_add] at this
    omega
  omega

def belongs (y : Nat) := 0 < y ∧ rev 2 y=y ∧ orbit 2 y 3=8*y

theorem characterization (y : Nat) :
    belongs y ↔ ∃ l, odd l ∧ l.reverse=l ∧ y=read (word l) := by
  constructor
  · rintro ⟨p,pal,e⟩
    have z := (threeSteps p pal).2.2.mp e
    obtain ⟨w,a,f,rfl⟩ := expansion p
    obtain ⟨u,b,g,eq⟩ := expansion (show 0 < 3*read w by omega)
    have m : w.reverse=w := by
      have d := (canonical two a f).2.2.1
      have r := (palindrome two _).mp pal.symm
      unfold read at r
      rw [← d,← List.map_reverse,List.reverse_reverse,← r]
    have n : read u.reverse=5*read w := by
      have v := (canonical two b g).2.2.2
      change rev 2 (read u) = read u.reverse at v
      rw [← v,eq,z]
    have good := accepted a b (sizes a f b g eq n) eq.symm (by rw [m,n])
    obtain ⟨l,o,j,rfl⟩ := unpad good f m
    exact ⟨l,o,j,rfl⟩
  · rintro ⟨l,o,m,rfl⟩
    have h := multiply o m
    exact ⟨h.1,h.2.1,(positive o m).2⟩

theorem original (h : belongs y) : VanLandingham.Lychrel 2 y ∧ ¬Coded.Lychrel two y := by
  obtain ⟨l,o,m,rfl⟩ := (characterization _).mp h
  exact ⟨(positive o m).1,fun u => ((VanLandingham.strict_iff two).mp u).2 h.2.1.symm⟩

theorem enter (o : odd l) (p : l.reverse=l) (i : Nat) :
    orbit 2 (read (word l)) (i+3) = orbit 2 ((strip l).seed 2) i := by
  rw [Nat.add_comm,splitTime two,(positive o p).2,(multiply o p).2.2.2]

theorem sameLabel (a : odd l) (b : odd k) (c : l.reverse=l) (d : k.reverse=k) :
    (∃ i j, orbit 2 (read (word l)) i = orbit 2 (read (word k)) j) ↔
      (strip l).key = (strip k).key := by
  rw [← meet two (r:=0) rfl (valid a c) (valid b d)]
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨i,j,by rw [← enter a c,← enter b d,splitTime two,splitTime two _ j,e]⟩
  · rintro ⟨i,j,e⟩
    exact ⟨i+3,j+3,by rw [enter a c,enter b d,e]⟩

theorem readInner (l k : List Nat) (p : Nat) (e : (strip l).inner p = (strip k).inner p) :
    l=k := by
  induction l generalizing p k with
  | nil => cases k <;> simp_all [strip,inner]
  | cons a l ih =>
    cases k with
    | nil => simp [strip,inner] at e
    | cons b k =>
      rw [strip,strip,inner,inner,List.cons.injEq] at e
      have v := e.1
      unfold weight at v
      obtain rfl : a=b := by omega
      rw [ih _ _ e.2]

theorem widthSeed (a : odd l) :
    width 2 (read (word l))+3 = (strip l).span+4 := by
  have h := (canonical two (wordOK l).1 (starts a).1).2.1
  have e := congrArg List.length (shiftWord a)
  rw [lenStart,List.length_append,lenBlank] at e
  exact (congrArg (·+3) h).trans e.symm

theorem disjoint (a : belongs x) (b : belongs y) (size : width 2 x=width 2 y)
    (i j : Nat) (e : orbit 2 x i = orbit 2 y j) : x=y := by
  obtain ⟨l,o,m,rfl⟩ := (characterization _).mp a
  obtain ⟨k,q,n,rfl⟩ := (characterization _).mp b
  have keyeq := (sameLabel o q m n).mp ⟨i,j,e⟩
  have v := valid o m
  have w := valid q n
  have u : (strip l).span=(strip k).span := by
    have := widthSeed o
    have := widthSeed q
    omega
  cases l with
  | nil => simp [odd] at o
  | cons h l =>
    cases k with
    | nil => simp [odd] at q
    | cons t k =>
      rw [strip] at v w
      have z := sameHead v w u keyeq
      unfold weight at z
      obtain rfl : h=t := by omega
      rw [readInner l k h keyeq]

#print axioms characterization
#print axioms original
#print axioms sameLabel
#print axioms disjoint
end TriplePal
