import SeamEnds

namespace DecimalSeam
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

open Middle (pair high low)
open Bytes.Run (shared)

/-- The outer j mirror sums. Positions past the width have value zero. -/
def profile (x y j : Nat) := ∀ i, i<j → pair ten x i=pair ten y i

theorem shared_profile (h : shared x y j) : profile x y j := by
  intro i l
  obtain ⟨u,v⟩ := h i l
  rw [pair,pair,u,v]

open DecimalPanel (Fits first)
open DecimalExtension (Sheet cell edge actual real_edge real_cell)
variable {a b q s d f : Nat} {g h l m : Gate}

/-- Two consecutive outermost sums determine the change in width.
The head guard excludes a spurious growing row with leading zero. -/
theorem leading (u : Fits ⟨d,first,g⟩ q s) (v : Fits ⟨f,first,h⟩ q s)
    (e : g.a≤q) : d=f := by
  simp only [Fits,Gate.good,Cell,first] at u v
  obtain ⟨p,_,_,x,y,c,w⟩ := u
  obtain ⟨k,_,_,z,t,b,l⟩ := v
  rcases p with rfl|rfl <;> rcases k with rfl|rfl <;> omega

theorem adjacent (u : Fits ⟨d,l,g⟩ q s) (v : Fits ⟨d,l,h⟩ q s) : g=h := by
  simp only [Fits,Gate.good,Cell] at u v
  obtain ⟨p,_,_,x,y,c,w⟩ := u
  obtain ⟨_,_,_,z,t,b,k⟩ := v
  apply DecimalStrip.equal_gate <;> rcases p with rfl|rfl <;> omega

theorem restore {S T : Sheet} (u : edge S a) (v : edge T b)
    (s : ∀ i, i<j → cell S a i) (w : ∀ i, i<j → cell T b i)
    (p : ∀ i, i<j → S.Q a i=T.Q b i) (r : ∀ i, i<j → S.Q (a+1) i=T.Q (b+1) i)
    (z : 0<j) : S.D a=T.D b ∧ ∀ i, i≤j → S.G a i=T.G b i := by
  obtain ⟨s₀,f⟩ := u
  obtain ⟨w₀,_⟩ := v
  have d : S.D a=T.D b := by
    have c := s 0 z
    have y := w 0 z
    rw [cell,s₀,p _ z,r _ z] at c
    rw [cell,w₀] at y
    rw [p _ z] at f
    exact leading c y f
  refine ⟨d,?_⟩
  intro i e
  induction i with
  | zero => rw [s₀,w₀]
  | succ i ih =>
    have c := s i e
    rw [cell,d,ih (by omega),p _ e,r _ e] at c
    exact adjacent c (w i e)

theorem recover_cut (a : 0<x) (b : 0<y) (p : profile x y j)
    (r : profile (next 10 x) (next 10 y) j) (z : 0<j) :
    factor x=factor y ∧ cut x j=cut y j := by
  obtain ⟨e,t⟩ := restore (real_edge a 0) (real_edge b 0)
    (fun i _ => real_cell a _ i) (fun i _ => real_cell b _ i) p r z
  exact ⟨e,t _ (Nat.le_refl _)⟩

theorem low_eq (a : 0<x) (b : 0<y) (p : profile x y j) (l : i≤j) :
    (cut x i).c=(cut y i).c := by
  induction i with
  | zero => rw [DecimalPanel.left_edge a,DecimalPanel.left_edge b]
  | succ i ih =>
    have c := DecimalStrip.full_cell a i
    have e := DecimalStrip.full_cell b i
    rw [p i l] at c
    have := ih (by omega)
    unfold Cell at c e
    omega

theorem inner_cuts (a : 0<x) (b : 0<y) (p : profile x y j)
    (d : factor x=factor y) (g : cut x j=cut y j) (l : i≤j) :
    cut x i=cut y i := by
  have all (k : Nat) : cut x (j-k)=cut y (j-k) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      by_cases q : j-(k+1)=0
      · rw [q,DecimalPanel.left_edge a,DecimalPanel.left_edge b]
      obtain ⟨u,e⟩ : ∃ u, j-(k+1)=u+1 := ⟨j-k-2,by omega⟩
      rw [e]
      have c := DecimalStrip.full_cell a u
      have f := DecimalStrip.full_cell b u
      have r := DecimalStrip.full_cell a (u+1)
      have s := DecimalStrip.full_cell b (u+1)
      rw [show j-k=u+1+1 by omega] at ih
      rw [d,p u (by omega)] at c
      rw [d,p (u+1) (by omega),ih] at r
      exact DecimalStrip.equal_gate (DecimalPanel.high_independent (DecimalStrip.factor_cases y)
        c.2.2.2.1 f.2.2.2.1 r.2.2.2.1 s.2.2.2.1 r.2.1 s.2.1) (low_eq a b p (by omega))
  simpa only [Nat.sub_sub_self l] using all (j-i)

theorem digits_next (a : 0<x) (b : 0<y) (p : profile x y j)
    (d : factor x=factor y) (g : cut x j=cut y j) :
    shared (next 10 x) (next 10 y) j := by
  intro i l
  have c := DecimalStrip.full_cell a i
  have e := DecimalStrip.full_cell b i
  rw [d,inner_cuts a b p d g (by omega : i≤j),inner_cuts a b p d g (i:=i+1) l,p i l] at c
  rcases DecimalStrip.factor_cases y with h|h <;>
    rw [h] at c e <;> unfold Cell at c e <;> omega

theorem boundary_iff (a : 0<x) (b : 0<y) (p : profile x y j) (z : 0<j) :
    profile (next 10 x) (next 10 y) j ↔ factor x=factor y ∧ cut x j=cut y j :=
  ⟨fun r => recover_cut a b p r z,fun ⟨d,g⟩ => shared_profile (digits_next a b p d g)⟩

end DecimalSeam
