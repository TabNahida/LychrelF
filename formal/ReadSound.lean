import ReadLocal

namespace DecimalSeventeen
open DecimalStrip (Gate Cell ten cut factor O W)
open DecimalSignal (At neutral)
open Middle (pair next)
set_option maxHeartbeats 3000000
set_option maxRecDepth 131072
variable {n x y j k t m r i b a p q h l u v d z s w : Nat}

/-- Two neutral gates with the same reading, at possibly different depths. -/
def EqualRead (x j y k : Nat) :=
  ∃ b≤1, factor x=factor y ∧ cut x j=neutral (factor x) b ∧
    cut y k=neutral (factor x) b

def Agree (x j y k n : Nat) :=
  ∀ t, t<n → EqualRead (O x t) j (O y t) k

def Avoid (x j n : Nat) := ∀ t, t<n → Q (O x t) j≠9

theorem later (x r : Nat) : O (T x) r=O x (r+1) := by
  unfold T
  rw [DecimalStrip.Fast.advance_eq]
  exact DecimalSignal.later x r

theorem tail (f : Agree x j y k (n+1)) : Agree (T x) j (T y) k n := by
  intro t h
  rw [later,later]
  exact f _ (by omega)

theorem skip (f : Avoid x j (n+1)) : Avoid (T x) j n := by
  intro t h
  rw [later]
  exact f _ (by omega)

theorem motion_all (p : 0<x) (e : factor x=d) (f : cut x j=neutral d b) :
    DecimalReset.Step d b (Q x j) (Q x (j+1)) (Q (T x) j) (Q (T x) (j+1)) :=
  DecimalReset.full_step (x:=x) (j:=j) (i:=0) p ⟨e,f⟩

theorem detected_all {A B L : Nat} {ds : List Nat}
    (p : 0<x) (u : 0<y)
    (e : Agree x j y k (n+1)) (f : Avoid x j (n+1)) (g : Avoid y k (n+1))
    (a : Q x j<Q y k) (l : Has A (Q x (j+1))) (r : Has B (Q y (k+1)))
    (m : Has L (Q x 0)) (t : clean (ds.reverse ++ trace x (n+1))=true) :
    probe n ds (Q x j) (Q y k) A B L=true := by
  induction n generalizing x y ds A B L
  all_goals
    have left : Q x j≠9 := f 0 (by omega)
    have right : Q y k≠9 := g 0 (by omega)
    obtain ⟨b,c,i,h,z⟩ : EqualRead x j y k := e 0 (by omega)
    have s := motion_all p rfl h
    have o := motion_all u i.symm z
    have d := DecimalStrip.factor_cases x
    have both : Q y k<9 ∨ 9<Q x j := by
      have s' := onSide s c left d
      have o' := onSide o c right d
      omega
    rw [probe]
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
    refine ⟨⟨⟨⟨⟨a,both⟩,l.nz⟩,r.nz⟩,m.nz⟩,?_⟩
    rw [trace] at t
  case zero =>
    rcases d with D|D
    · refine Or.inr ⟨(root_flat p D m).nz,?_⟩
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,D,trace] using t
    · refine Or.inl ⟨(root_gain p D m).nz,?_⟩
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,D,trace] using t
  case succ n ih =>
    have sub {A B L : Nat} {ds : List Nat} := ih (A:=A) (B:=B) (L:=L) (ds:=ds) (step_pos p) (step_pos u)
      (tail e) (skip f) (skip g)
    have bound := pair_bound y k
    rcases d with D|D <;> rw [D] at s o t
    · obtain ⟨i,I,X,U⟩ := along s c left l
      obtain ⟨b',J,Y,V⟩ := along o c right r
      refine Or.inr (List.any_eq_true.mpr ⟨i,by simp;omega,
        List.any_eq_true.mpr ⟨b',by simp;omega,?_⟩⟩)
      rw [←X,←Y]
      refine sub (A:=_) (B:=_) (L:=_) (ds:=1::ds) ?_ U V (root_flat p D m) ?_
      · rw [X,Y]
        exact stay_less a both bound I J
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using t
    · obtain ⟨X,U⟩ := across s c left l
      obtain ⟨Y,V⟩ := across o c right r
      apply Or.inl
      rw [←X,←Y]
      refine sub (A:=_) (B:=_) (L:=_) (ds:=10::ds) ?_ U V (root_gain p D m) ?_
      · rw [X,Y]
        exact jump_less a both bound
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using t

theorem motion (w : j+2≤W x) (e : factor x=d) (f : cut x j=neutral d b) :
    DecimalReset.Step d b (Q x j) (Q x (j+1)) (Q (T x) j) (Q (T x) (j+1)) :=
  DecimalReset.step_of (x:=x) (j:=j) (i:=0) w ⟨e,f⟩

theorem detected {A B L : Nat} {ds : List Nat}
    (p : 0<x) (u : 0<y) (_w : j+2≤W x) (_v : k+2≤W y)
    (e : Agree x j y k (n+1)) (f : Avoid x j (n+1)) (g : Avoid y k (n+1))
    (a : Q x j<Q y k) (l : Has A (Q x (j+1))) (r : Has B (Q y (k+1)))
    (m : Has L (Q x 0)) (t : clean (ds.reverse ++ trace x (n+1))=true) :
    probe n ds (Q x j) (Q y k) A B L=true :=
  detected_all p u e f g a l r m t

end DecimalSeventeen
