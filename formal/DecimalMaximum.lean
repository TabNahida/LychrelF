import DecimalAncestry

/-!
The exact maximum number of different intermediate integers with
an n-digit predecessor and a common output. All three numbers use
ordinary decimal reversal without padding.
-/
namespace DecimalAncestor
open Coded
set_option maxHeartbeats 1200000

def Intermediate (n N y : Nat) :=
  0 < y ∧ Ordinary.width 10 y = n ∧ y + Ordinary.rev 10 y = N ∧
    ∃ x, 0 < x ∧ Ordinary.width 10 x = n ∧ x + Ordinary.rev 10 x = y

def rep (n : Nat) : W := (digits (by decide : 1 < 10) n).reverse

theorem valRep (n : Nat) : value (rep n) = n := by
  unfold value rep
  rw [List.reverse_reverse,(EndpointGrowth.standard_form (by decide : 1 < 10) n).1]

theorem repWidth (n : Nat) : (rep n).length = Ordinary.width 10 n := by
  rw [Ordinary.width_eq (by decide : 1 < 10)]
  exact List.length_reverse

theorem repSum (n : Nat) : mirrorSum (rep n) = n + Ordinary.rev 10 n := by
  rw [mirrorSum,valRep,Ordinary.reversal (by decide : 1 < 10)]
  simp [rep]

theorem canonical {x : W} (p : 0 < lead x) : rep (value x) = x := by
  rw [rep,(correct (by decide : 1 < 10) _ p).2,List.reverse_reverse]

theorem positiveValue {x : W} (p : 0 < lead x) : 0 < value x := by
  apply Nat.lt_of_lt_of_le _ (correct (by decide : 1 < 10) _ p).1
  cases x with
  | nil => simp [lead] at p
  | cons => simp

theorem upper {ys : List Nat} {n N : Nat} (nd : ys.Nodup)
    (valid : ∀ y ∈ ys, Intermediate n N y) : ys.length ≤ maximum n := by
  have a : (ys.map rep).Nodup :=
    List.Pairwise.map _ (fun x y ne e => ne (by rw [← valRep x,← valRep y,e])) nd
  rw [← List.length_map (f:=rep)]
  apply upperWords (N:=N) a
  intro w i
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp i
  obtain ⟨_,l,s,x,p,m,r⟩ := valid y h
  refine ⟨by rw [repWidth,l],by rw [repSum,s],rep x,?_,?_,?_⟩
  · exact (EndpointGrowth.standard_form (by decide : 1 < 10) x).2 p
  · rw [repWidth,repWidth,l,m]
  · rw [repSum,r,valRep]

theorem attainable {n : Nat} (h : 0 < n) :
    ∃ (N : Nat) (ys : List Nat), ys.Nodup ∧ ys.length=maximum n ∧
      ∀ y, y ∈ ys ↔ Intermediate n N y := by
  obtain ⟨N,us,nd,len,valid⟩ := attain h
  have nd' : (us.map value).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro x y i j ne e
    exact ne (by rw [← canonical (valid x i).1,← canonical (valid y j).1,e])
  have l : (us.map value).length = maximum n := by rw [List.length_map,len]
  have yes : ∀ y ∈ us.map value, Intermediate n N y := by
    intro y i
    obtain ⟨v,p,rfl⟩ := List.mem_map.mp i
    obtain ⟨a,b,c,x,d,e,f⟩ := valid v p
    refine ⟨positiveValue a,?_,?_,value x,positiveValue d,?_,?_⟩
    · rw [← repWidth,canonical a,b]
    · rw [← repSum,canonical a,c]
    · rw [← repWidth,canonical d,e,b]
    · rw [← repSum,canonical d,f]
  refine ⟨N,us.map value,nd',l,fun y => ⟨yes y,?_⟩⟩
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
end DecimalAncestor
