import ShiftGraph

/-! Parse the two digit streams synchronously. Each visit to A or F
starts one chunk. The delay between the next pair of boundaries is
one less than a strictly positive height. -/
namespace Shift
open PowerCuts PowerCuts.Strip RadixShift
set_option maxHeartbeats 2400000
variable {b : Nat} {s t z : Cut} {x y : List Nat}

theorem front (hb : 1 < b) (p : Finish b z) (w : Walk b s x y z)
    (i : s=A ∨ s=F) :
    ∃ u v, x=1::0::u ∧ y=0::0::v ∧ Walk b (inv b (C (b-1))) u v z := by
  cases w with
  | stop =>
    rcases i with rfl|rfl <;> simp [Finish,A,F,E,inv] at p <;> omega
  | @go _ t _ _ _ h a =>
    have e := nextB hb p h a i
    subst t
    cases a with
    | stop => simp [Finish,E,B,inv] at p
    | @go _ t _ _ _ j d =>
      have r := fromB hb j
      subst t
      refine ⟨_,_,?_,?_,d⟩
      · rcases i with rfl|rfl <;> rfl
      · simp [inv,C,B]

theorem across (hb : 1 < b) (odd : (b-1)%2=1) (p : Finish b z)
    (w : Walk b (C (b-1)) x y z) :
    ∃ g u v t, x=blank (g+2) ++ u ∧ y=run b g ++ [0,1] ++ v ∧
      (t=E ∨ t=F) ∧ Walk b t u v z := by
  induction x generalizing y with
  | nil => cases w; simp [Finish,C,E,inv] at p; omega
  | cons k x ih =>
    cases w with
    | @go _ t _ _ _ h w =>
      rcases fromC hb odd p h w with rfl|rfl
      · cases w with
        | stop => simp [Finish,C,D,E,inv] at p; omega
        | @go _ t _ _ _ a r =>
          have i := fromD hb p a r
          refine ⟨0,_,_,_,rfl,?_,i,r⟩
          rcases i with rfl|rfl <;> rfl
      · obtain ⟨g,u,v,t,ex,ey,i,r⟩ := ih w
        exact ⟨g+1,u,v,t,by rw [ex]; rfl,by rw [ey]; rfl,i,r⟩

theorem tailG (hb : 1 < b) (p : Finish b z) (w : Walk b G x y z) :
    ∃ q u v, x=blank q ++ u ∧ y=blank q ++ v ∧ Walk b A u v z := by
  induction x generalizing y with
  | nil => cases w; simp [Finish,G,E,inv] at p
  | cons k x ih =>
    cases w with
    | @go _ t _ _ _ h w =>
      rcases spring hb h (Or.inr rfl) with rfl|rfl
      · exact ⟨1,_,_,rfl,rfl,w⟩
      · obtain ⟨q,u,v,ex,ey,r⟩ := ih w
        exact ⟨q+1,u,v,by rw [ex]; rfl,by rw [ey]; rfl,r⟩

theorem tailE (hb : 1 < b) (p : Finish b z) (w : Walk b s x y z) (i : s=E ∨ s=F) :
    (x=[] ∧ y=[] ∧ z=E) ∨
    ∃ q u v t, x=blank q ++ u ∧ y=blank q ++ v ∧ (t=A ∨ t=F) ∧ Walk b t u v z := by
  rcases i with rfl|rfl
  · cases w with
    | stop => exact Or.inl ⟨rfl,rfl,rfl⟩
    | @go _ t _ _ _ h w =>
      right
      rcases spring hb h (Or.inl rfl) with rfl|rfl
      · exact ⟨1,_,_,A,rfl,rfl,Or.inl rfl,w⟩
      · obtain ⟨q,u,v,ex,ey,r⟩ := tailG hb p w
        exact ⟨q+1,u,v,A,by rw [ex]; rfl,by rw [ey]; rfl,Or.inl rfl,r⟩
  · exact Or.inr ⟨0,x,y,F,rfl,rfl,Or.inr rfl,w⟩

/-- Every internal height is at least k. -/
def above (k : Nat) : Strip → Prop
  | tip _ => True
  | add _ h s => k ≤ h ∧ above k s

theorem backIntro (b g p : Nat) :
    (bar b (chunk b (g+p))).reverse = blank (g+p+1) ++ [b-1,b-1-1] := by
  rw [chunk,barCat,barRun,List.reverse_append]
  simp [blank,bar]

theorem backLong (b q : Nat) (u : Strip) :
    u.back b (q+1)=blank q ++ u.back b 1 := by
  have merge (g : Nat) : blank (g+(q+1)+1)=blank q ++ blank (g+1+1) := by
    simp only [blank,List.replicate_append_replicate,show g+(q+1)+1=q+(g+1+1) by omega]
  cases u <;> simp only [back,backIntro,merge,List.append_assoc]


theorem head2 (hb : 1 < b) (odd : (b-1)%2=1) (p : Finish b z)
    (w : Walk b s x y z) (i : s=A ∨ s=F) :
    ∃ g u v t, x=chunk b (g+1) ++ bar b u ∧
      y=(bar b (chunk b (g+1))).reverse ++ bar b v ∧
      (t=E ∨ t=F) ∧ Walk b t u v (inv b z) := by
  obtain ⟨a,c,rfl,rfl,l⟩ := front hb p w i
  have r := l.invert
  rw [show inv b (inv b (C (b-1)))=C (b-1) by simp [inv,C]] at r
  obtain ⟨g,u,v,t,ex,ey,j,o⟩ := across hb odd (p.invert hb) r
  refine ⟨g,u,v,t,?_,?_,j,o⟩
  · rw [← twice l.valid.1,ex,barCat,barBlank,chunk]
    rfl
  · rw [← twice l.valid.2,ey,barCat,barCat,barRun,backIntro]
    simp only [List.append_assoc,blank,List.replicate_succ,bar,List.map_cons,
      List.map_nil,List.cons_append,List.nil_append,Nat.sub_zero]

theorem extend (b g q : Nat) (u : Strip) :
    chunk b (g+1) ++ bar b (blank q ++ u.start b) =
       (add g (q+1) u).start b ∧
    (bar b (chunk b (g+1))).reverse ++ bar b (blank q ++ u.back b 1) =
       (add g (q+1) u).back b 1 := by
  constructor
  · rw [start,barCat,barBlank,chunk,chunk]
    simp only [List.append_assoc,RadixShift.run]
    rw [← List.append_assoc (List.replicate _ _),List.replicate_append_replicate,
      show g+1+1+q=g+(q+1)+1 by omega]
  · rw [back,backLong b q]

theorem parse (hb : 1 < b) (odd : (b-1)%2=1) (p : Finish b z)
    (w : Walk b s x y z) (i : s=A ∨ s=F) :
    ∃ d : Strip, x=d.start b ∧ y=d.back b 1 ∧ above 1 d ∧
      z=(if d.even then E else inv b E) := by
  generalize hn : x.length = n
  induction n using Nat.strongRecOn generalizing x s y z with
  | ind n ih =>
    obtain ⟨g,u,v,t,ex,ey,j,e⟩ := head2 hb odd p w i
    rcases tailE hb (p.invert hb) e j with ⟨rfl,rfl,stop⟩|⟨q,a,c,t,rfl,rfl,ok,next⟩
    · have ez := p.restore hb
      rw [stop] at ez
      exact ⟨tip g,by simpa [start,bar] using ex,by simpa [back,bar] using ey,
        trivial,ez.symm⟩
    · have len : a.length < x.length := by
        rw [ex,List.length_append,chunkSize,lenBar,List.length_append]
        omega
      obtain ⟨d,rfl,rfl,pos,out⟩ := ih a.length (by omega) (p.invert hb) next ok rfl
      have ends := p.restore hb
      rw [out] at ends
      refine ⟨add g (q+1) d,ex.trans (extend ..).1,ey.trans (extend ..).2,
        ⟨by omega,pos⟩,?_⟩
      cases a : d.even <;> simp [even,a] at ends ⊢
      · rw [← ends]
        exact Finish.restore hb (Or.inl rfl)
      · exact ends.symm

end Shift
