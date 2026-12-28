import DecimalJointLower

/-!
With ordinary decimal reversal, the predecessor has the same width
or exactly one less. This removes the input width restriction altogether.
-/
namespace DecimalAncestor.Rise
open Coded
set_option maxHeartbeats 1000000

theorem canonicalWidth {u : W} (pos : 0 < lead u) :
    10^(u.length-1) ≤ value u := by
  cases u with
  | nil => simp [lead] at pos
  | cons a v =>
    change 0 < a.val at pos
    have h := Nat.mul_le_mul_right (10^v.length) (show 1≤a.val from pos)
    change _ ≤ value ([a]++v)
    rw [value_append,one]
    simp only [List.length_cons,Nat.add_sub_cancel]
    rw [Nat.one_mul] at h
    omega

theorem fitsWidth {N : Nat} (h : 0<N) : Proper (Ordinary.width 10 N) N := by
  have p : 0<lead (rep N) := (EndpointGrowth.standard_form (by decide : 1<10) N).2 h
  have a := canonicalWidth p
  have b := EndpointGrowth.word_bound (by decide : 1<10) (rep N)
  rw [repWidth,valRep] at a b
  exact ⟨a,b⟩

theorem widthOf {n N : Nat} (h : Proper n N) : Ordinary.width 10 N=n := by
  obtain ⟨l,u⟩ := h
  have p := Nat.pow_pos (n:=n-1) (by decide : 0<10)
  obtain ⟨a,b⟩ := fitsWidth (N:=N) (by omega)
  by_cases t : Ordinary.width 10 N<n
  · have := Nat.pow_le_pow_right (by decide : 0<10) (show Ordinary.width 10 N ≤ n-1 by omega)
    omega
  by_cases t' : n<Ordinary.width 10 N
  · have := Nat.pow_le_pow_right (by decide : 0<10) (show n ≤ Ordinary.width 10 N-1 by omega)
    omega
  omega

theorem alternatives {x y : W} (hx : 0 < lead x) (hy : 0 < lead y)
    (step : mirrorSum x = value y) : Parent y := by
  have X := EndpointGrowth.word_bound (by decide : 1<10) x
  have X' := EndpointGrowth.word_bound (by decide : 1<10) x.reverse
  rw [List.length_reverse] at X'
  have Y := EndpointGrowth.word_bound (by decide : 1<10) y
  have xl := canonicalWidth hx
  have yl := canonicalWidth hy
  have p : x.length ≤ y.length := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_le_pow_right (by decide : 0<10) (show y.length ≤ x.length-1 by omega)
    unfold mirrorSum at step
    omega
  by_cases len : x.length = y.length
  · exact Or.inl ⟨x,hx,len,step⟩
  have l : y.length=x.length+1 := by
    apply Classical.byContradiction
    intro h
    have e := Nat.pow_le_pow_right (by decide : 0<10) (show x.length+1 ≤ y.length-1 by omega)
    rw [Nat.pow_succ] at e
    unfold mirrorSum at step
    omega
  right
  cases y with
  | nil => simp at l
  | cons a v =>
    change 0<a.val at hy
    have w : x.length=v.length := by simpa using l.symm
    change mirrorSum x = value ([a]++v) at step
    rw [value_append,one,← w] at step
    have a1 : a.val=1 := by
      by_cases c : 2 ≤ a.val
      · have := Nat.mul_le_mul_right (10^x.length) c
        unfold mirrorSum at step
        omega
      omega
    have e : a=1 := Fin.ext a1
    subst a
    exact ⟨v,x,rfl,hx,w,by rw [step,w];rfl⟩

theorem source {w : W} (p : Parent w) :
    ∃ x : W, 0<lead x ∧ mirrorSum x=value w := by
  rcases p with ⟨x,h,_,a⟩|⟨v,x,rfl,h,_,a⟩
  · exact ⟨x,h,a⟩
  · refine ⟨x,h,?_⟩
    change mirrorSum x=value ([(1:D)]++v)
    rw [value_append,one]
    exact a

theorem wordUpper {ys : List W} {n N : Nat}
    (nd : ys.Nodup) (good : ∀ y ∈ ys, y.length=n ∧ mirrorSum y=N ∧ Parent y) :
    ys.length ≤ joint n := by
  cases ys with
  | nil => exact Nat.zero_le _
  | cons y ys =>
    obtain ⟨l,s,_⟩ := good y (by simp)
    obtain ⟨z,q,p⟩ := hasProfile y
    rw [←l,profileWidth p]
    apply atMost nd
    intro a i
    obtain ⟨u,v,w⟩ := good a i
    exact ⟨sameProfile p (u.trans l.symm) (v.trans s.symm),w⟩

def HasParent (n N y : Nat) :=
  0<y ∧ Ordinary.width 10 y=n ∧ y+Ordinary.rev 10 y=N ∧
    ∃ x, 0<x ∧ x+Ordinary.rev 10 x=y

theorem upper {n N : Nat} {ys : List Nat} (nd : ys.Nodup)
    (ok : ∀ y ∈ ys, HasParent n N y) : ys.length ≤ joint n := by
  have a : (ys.map rep).Nodup :=
    List.Pairwise.map _ (fun x y ne e => ne (by rw [←valRep x,←valRep y,e])) nd
  rw [← List.length_map (f:=rep)]
  apply wordUpper (N:=N) a
  intro w i
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp i
  obtain ⟨p,l,s,x,d,e⟩ := ok y h
  refine ⟨by rw [repWidth,l],by rw [repSum,s],?_⟩
  exact alternatives (x:=rep x) (EndpointGrowth.standard_form (by decide : 1<10) x |>.2 d)
    (EndpointGrowth.standard_form (by decide : 1<10) y |>.2 p) (by rw [repSum,e,valRep])

theorem attainable {n : Nat} (h : 0<n) :
    ∃ (N : Nat) (ys : List Nat), Ordinary.width 10 N=n ∧ ys.Nodup ∧ ys.length=joint n ∧
      ∀ y, y ∈ ys ↔ HasParent n N y := by
  obtain ⟨N,us,proper,nd,len,valid⟩ := attainedAll h
  have nd' : (us.map value).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro x y i j ne e
    exact ne (by rw [←canonical (valid x i).1,←canonical (valid y j).1,e])
  have l : (us.map value).length=joint n := by rw [List.length_map,len]
  have yes : ∀ y ∈ us.map value, HasParent n N y := by
    intro y i
    obtain ⟨v,p,rfl⟩ := List.mem_map.mp i
    obtain ⟨a,b,c,r⟩ := valid v p
    obtain ⟨x,d,e⟩ := source r
    exact ⟨positiveValue a,by rw [←repWidth,canonical a,b],by rw [←repSum,canonical a,c],
      value x,positiveValue d,by rw [←repSum,canonical d,e]⟩
  refine ⟨N,us.map value,widthOf proper,nd',l,fun y => ⟨yes y,?_⟩⟩
  intro u
  apply Classical.byContradiction
  intro no
  have extra := upper (n:=n) (N:=N) (List.nodup_cons.mpr ⟨no,nd'⟩)
    (fun w p => by
      rcases List.mem_cons.mp p with rfl|p
      · exact u
      · exact yes w p)
  rw [List.length_cons,l] at extra
  omega

#print axioms upper
#print axioms attainable
end DecimalAncestor.Rise
