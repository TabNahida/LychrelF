import SpacingGap

namespace DecimalRead.Template.Spacing
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {x i j k t n : Nat}
attribute [local irreducible] idAt tick safe gainBit prior

/-- Start on a diamond and observe another diamond within twelve additions
after each time strictly before n. In particular n itself is observed. -/
structure Survey (x n : Nat) : Prop where
  positive : 0<x
  first : safe (idAt x)
  more : ∀ t, t<n → ∃ d, 0<d ∧ d≤12 ∧ t+d≤n ∧ safe (idAt (O x (t+d)))

theorem earliest (hx : 0<x) (f : safe (idAt x)) (k0 : 0<k)
    (top : k≤12) (s : safe (idAt (O x k))) : ∃ d, d≤k ∧ Gap x d := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases a : ∃ j, 0<j ∧ j<k ∧ safe (idAt (O x j))
    · obtain ⟨j,b,c,e⟩ := a
      obtain ⟨d,r,g⟩ := ih j c b (by omega) e
      exact ⟨d,by omega,g⟩
    exact ⟨k,Nat.le_refl _,hx,f,⟨k0,top⟩,s,fun j b c e => a ⟨j,b,c,e⟩⟩

theorem start (w : Survey x n) (lt : i<n) (s : safe (idAt (O x i))) :
    ∃ k, i+k≤n ∧ Gap (O x i) k := by
  obtain ⟨d,h,l,r,u⟩ := w.more i lt
  rw [←shift] at u
  obtain ⟨k,a,g⟩ := earliest (at_pos w.positive i) s h l u
  exact ⟨k,by omega,g⟩

theorem cover (w : Survey x n) (lt : t<n) :
    ∃ i k, i≤t ∧ t<i+k ∧ i+k≤n ∧ Gap (O x i) k := by
  induction t with
  | zero =>
    have r : safe (idAt (O x 0)) := w.first
    obtain ⟨k,l,g⟩ := start w lt r
    have := g.length
    exact ⟨0,k,by omega,by omega,l,g⟩
  | succ t ih =>
    obtain ⟨i,k,a,b,l,g⟩ := ih (by omega)
    by_cases e : t+1=i+k
    · have z := g.last
      rw [shift,←e] at z
      obtain ⟨d,v,m⟩ := start w lt z
      have := m.length
      exact ⟨t+1,d,by omega,by omega,v,m⟩
    exact ⟨i,k,by omega,by omega,l,g⟩

theorem previous (w : Survey x n) (t0 : 0<t) (tn : t≤n) (s : safe (idAt (O x t))) :
    ∃ i k, i+k=t ∧ Gap (O x i) k := by
  obtain ⟨i,k,a,b,l,g⟩ := cover w (show t-1<n by omega)
  have e : i+k=t := by
    by_cases h : i+k=t
    · exact h
    exfalso
    apply g.missing (t-i) (by omega) (by omega)
    rw [shift,show i+(t-i)=t by omega]
    exact s
  exact ⟨i,k,e,g⟩

theorem phase (w : Survey x n) (h : t≤n) (s : safe (idAt (O x t))) :
    idAt (O x t) = tick (idAt x) t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases b : t=0
    · subst t; rw [tick]; rfl
    obtain ⟨i,k,e,g⟩ := previous w (by omega) h s
    have := g.length
    have y := ih i (by omega) (by omega) g.first
    have z := (forecast g).last
    rw [shift,y,←plus,e] at z
    exact z

theorem growth (w : Survey x n) (lt : t<n) :
    G (O x t) = gainBit (tick (idAt x) t) := by
  obtain ⟨i,k,a,b,l,g⟩ := cover w lt
  have z := ((forecast g).fits (t-i) (by omega)).1
  rw [phase w (by omega) g.first,←plus,shift,Nat.add_sub_of_le a] at z
  exact z

/-- The last columns of a first return constrain the previous term. -/
theorem predecessor (w : Survey x n) (lt : t+1≤n) (s : safe (idAt (O x (t+1)))) :
    (idAt (O x (t+1))=45 → idAt (O x t)=53) ∧
    (idAt (O x (t+1))=50 → idAt (O x t)=49) ∧
    (idAt (O x (t+1))=49 → idAt (O x t)=48) ∧
    (idAt (O x (t+1))=48 → read (O x t) = ⟨17,1,3,3⟩ ∨ read (O x t) = ⟨17,1,3,12⟩) := by
  obtain ⟨i,k,e,g⟩ := previous w (by omega) lt s
  have := g.length
  have z := (forecast g).before
  rw [shift,e,shift,show i+(k-1)=t by omega,prior,decide_eq_true_eq] at z
  refine ⟨?_,?_,?_,z.2.2.2⟩
  · intro p; obtain ⟨m,h⟩ := z.1 p
    rwa [show t=i by omega]
  · intro p; obtain ⟨m,h⟩ := z.2.1 p
    rwa [show t=i by omega]
  intro p; obtain ⟨m,h⟩ := z.2.2.1 p
  rwa [show t=i by omega]

end DecimalRead.Template.Spacing
