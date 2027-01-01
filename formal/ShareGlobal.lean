import ShareWidths

/-! The same dyadic upper bound for the entire inverse image,
even when both widths occur. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

variable {N : Nat} {ys ps : List W}

def All (N : Nat) (ps : List W) :=
  ∀ w, 0<lead w → mirrorSum w=N → w∈ps

def SomeReached (N : Nat) (ys : List W) :=
  ∀ w∈ys, 0<lead w ∧ mirrorSum w=N ∧ reached w

theorem single_count (all : All N ps) (size : ps.length≤2^k) (d : ys.Nodup)
    (ok : SomeReached N ys) (width : ∀ w∈ys, w.length=n) : ys.length≤fib (k+2) := by
  have given (w : W) (h : w∈ys) : Given N n w ∧ reached w :=
    ⟨⟨(ok w h).1,width w h,(ok w h).2.1⟩,(ok w h).2.2⟩
  by_cases empty : ys=[]
  · simp [empty]
  obtain ⟨w,hit⟩ : ∃ w, w∈ys := List.exists_mem_of_ne_nil ys empty
  have u := (given _ hit).1
  by_cases l : n≤1
  · have small : ys⊆[w] := fun {v} h => List.mem_singleton.mpr (one_digit (given _ h).1 u l)
    exact Nat.le_trans (d.length_le_of_subset small) (positive (by omega))
  obtain ⟨q,qs,v,p,g,e⟩ := one_family u (by omega)
  have sub : family q qs v⊆ps := by
    intro z h
    obtain ⟨a,_,b⟩ := (e z).mp h
    exact all z a b
  have enough : (family q qs v).length≤2^k :=
    Nat.le_trans ((family_distinct q qs v).length_le_of_subset sub) size
  have sub' : ys⊆nonroots q qs v := by
    intro u j
    exact ((exact_nonroots _ _ _).2 _).mpr ⟨(e _).mpr (given _ j).1,(given _ j).2⟩
  exact Nat.le_trans (d.length_le_of_subset sub') (size_bound _ p g enough)

theorem both_count (all : All N ps) (size : ps.length≤2^k) (d : ys.Nodup)
    (ok : SomeReached N ys) (width : ∀ a∈ys, a.length=n ∨ a.length=n+1)
    (big : Given N (n+1) w) (small : Given N n u) :
    ys.length≤fib (k+2) := by
  obtain ⟨l,r,t,b,f⟩ := mixing big small
  obtain ⟨q,qs,v,p,g,e⟩ := one_family big (by omega)
  have nd : (family q qs v++family 11 r t).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨family_distinct _ _ _,family_distinct _ _ _,?_⟩
    intro x hx y hy eq
    have a := ((e x).mp hx).2.1
    have c := ((f y).mp hy).2.1
    rw [eq] at a
    omega
  have sub : family q qs v++family 11 r t⊆ps := by
    intro z h
    rcases List.mem_append.mp h with left|right
    · obtain ⟨a,_,b⟩ := (e z).mp left
      exact all z a b
    obtain ⟨a,_,b⟩ := (f z).mp right
    exact all z a b
  have enough := Nat.le_trans (nd.length_le_of_subset sub) size
  rw [List.length_append] at enough
  have sub' : ys⊆nonroots q qs v++nonroots 11 r t := by
    intro a h
    obtain ⟨x,y,z⟩ := ok a h
    rw [List.mem_append,(exact_nonroots _ _ _).2,(exact_nonroots _ _ _).2,e,f]
    rcases width a h with c|c
    · exact .inr ⟨⟨x,c,y⟩,z⟩
    · exact .inl ⟨⟨x,c,y⟩,z⟩
  have h := d.length_le_of_subset sub'
  rw [List.length_append] at h
  exact Nat.le_trans h (two_sizes g b p enough)

theorem word_count (all : All N ps) (size : ps.length≤2^k) (d : ys.Nodup)
    (ok : SomeReached N ys) : ys.length≤fib (k+2) := by
  let n := (rep N).length-1
  have width (w : W) (i : w∈ys) : w.length=n ∨ w.length=n+1 := by
    have a := widths (value w)
    rw [←repSum,canonical (ok _ i).1,(ok _ i).2.1] at a
    unfold n
    omega
  by_cases small : ∃ u∈ys, u.length=n
  · obtain ⟨u,hu,lu⟩ := small
    by_cases big : ∃ w∈ys, w.length=n+1
    · obtain ⟨w,hw,lw⟩ := big
      exact both_count all size d ok width ⟨(ok w hw).1,lw,(ok w hw).2.1⟩
        ⟨(ok u hu).1,lu,(ok u hu).2.1⟩
    exact single_count all size d ok fun w i => (width w i).resolve_right fun l => big ⟨w,i,l⟩
  exact single_count all size d ok fun w i => (width w i).resolve_left fun l => small ⟨w,i,l⟩

def first (N y : Nat) := 0<y ∧ y+Ordinary.rev 10 y=N
def second (N y : Nat) := first N y ∧ ∃ x, first y x

theorem global_bound {xs zs : List Nat} (all : ∀ y, first N y → y∈xs)
    (size : xs.length≤2^k) (d : zs.Nodup) (good : ∀ y∈zs, second N y) :
    zs.length≤fib (k+2) := by
  have members : All N (xs.map rep) := by
    intro w h e
    exact List.mem_map.mpr ⟨value w,all _ ⟨positiveValue h,by rw [←repSum,canonical h,e]⟩,
      canonical h⟩
  have nd : (zs.map rep).Nodup :=
    List.Pairwise.map _ (fun x y ne e => ne (by rw [←valRep x,←valRep y,e])) d
  have ok : SomeReached N (zs.map rep) := by
    intro w h
    obtain ⟨y,g,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨p,t⟩,x,a,b⟩ := good y g
    exact ⟨(EndpointGrowth.standard_form (by decide : 1<10) y).2 p,
      (repSum y).trans t,x,a,b.trans (valRep _).symm⟩
  simpa using word_count members (k:=k) (by simpa using size) nd ok

#print axioms global_bound
end DecimalShare
