import SpacingBound
namespace DecimalRead.Template.Spacing
open Guard.Budget (ten)
open Middle (pair low high)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {x i j t n k : Nat}
attribute [local irreducible] idAt tick safe gainBit

/-- A hit forces the exact short gap and the four outer sums on either
side of the addition. -/
theorem contact (w : Survey x n) (lt : t<n) (p : hit x t) :
    read (O x t) = ⟨8,9,4,4⟩ ∧ read (O x (t+1)) = ⟨16,18,8,8⟩ ∧
    ∃ i k, i+k≤n ∧ Gap (O x i) k ∧
      ((idAt (O x i)=45 ∧ k=7 ∧ t=i+3) ∨ (idAt (O x i)=50 ∧ k=11 ∧ t=i+7)) := by
  obtain ⟨i,k,a,b,l,g⟩ := cover w lt
  have e : hit (O x i) (t-i) := by
    unfold hit
    rw [shift,show i+(t-i+1)=t+1 by omega]
    exact p
  have u : t-i<k := by omega
  have h := ((forecast g).fits _ u).2 e
  have d := (forecast g).length _ u e
  rw [event,Bool.and_eq_true,timeOK,decide_eq_true_eq,decide_eq_true_eq,shift,shift,
      show i+(t-i)=t by omega, show i+(t-i+1)=t+1 by omega] at h
  rw [duration,decide_eq_true_eq] at d
  exact ⟨h.2.1,h.2.2,i,k,l,g,by omega⟩

def regular (x k : Nat) :=
  ∀ t, ∃ d, 0<d ∧ d≤k ∧ safe (idAt (O x (t+d)))

theorem finish (hx : 0<x) (s : safe (idAt x)) (f : regular x k) (l : k≤12) (t : Nat) :
    ∃ n, t<n ∧ Survey x n := by
  obtain ⟨d,a,b,c⟩ := f t
  refine ⟨t+d,by omega,hx,s,?_⟩
  intro i h
  obtain ⟨m,g,j,r⟩ := f i
  by_cases e : i+m≤t+d
  · exact ⟨m,g,by omega,e,r⟩
  exact ⟨t+d-i,by omega,by omega,by omega,by rw [Nat.add_sub_of_le (by omega)]; exact c⟩

theorem afterTen (hx : 0<x) (s : safe (idAt x)) (f : regular x 12) :
    Coded.Lychrel ten (O x 11) := by
  apply (Ordinary.equivalence ten _).mpr
  refine ⟨at_pos hx 11,fun t => ?_⟩
  change O (O x 11) t ≠ Ordinary.rev 10 (O (O x 11) t)
  rw [shift,show 11+t=t+10+1 by omega]
  obtain ⟨n,l,w⟩ := finish hx s f (by decide) (t+10)
  intro p
  have h := only w l p
  omega

theorem fromStart (hx : 0<x) (s : safe (idAt x)) (f : regular x 12)
    (a : idAt x=45 → ¬hit x 3) (b : idAt x=50 → ¬hit x 7)
    (c : idAt x=49 → ¬hit x 8) (d : idAt x=48 → ¬hit x 9) :
    Coded.Lychrel ten (T x) := by
  apply (Ordinary.equivalence ten _).mpr
  refine ⟨pos hx,fun t => ?_⟩
  change O (T x) t ≠ Ordinary.rev 10 (O (T x) t)
  rw [along]
  intro p
  obtain ⟨n,l,w⟩ := finish hx s f (by decide) t
  rcases only w l p with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
  · exact a u p
  · exact b u p
  · exact c u p
  exact d u p

theorem withinTen (hx : 0<x) (s : safe (idAt x)) (f : regular x k) (top : k≤10)
    (p : hit x t) : idAt x = 45 ∧ t = 3 := by
  obtain ⟨n,l,w⟩ := finish hx s f (by omega) t
  obtain ⟨_,_,i,m,r,g,a⟩ := contact w l p
  obtain ⟨u,b,c,d⟩ := f i
  have e : m≤u := by
    by_cases h : m≤u
    · exact h
    exfalso
    rw [←shift] at d
    exact g.missing u b (by omega) d
  rcases a with ⟨z,m7,b⟩|⟨_,m11,_⟩
  · have h : hit (O x i) 3 := by
      unfold hit; rw [shift,show i+(3+1)=t+1 by omega]; exact p
    have y := short_time w (by omega) g z (by omega) h
    subst i
    exact ⟨z,by omega⟩
  omega

/-- With a seven-step gap the later sample may use any of the 125 labels. -/
def sevenLabels (x : Nat) :=
  ∀ t, ∃ d, 0<d ∧ d≤7 ∧ idAt (O x (t+d))<125

theorem upgrade (hx : 0<x) (s : safe (idAt x)) (f : sevenLabels x) : regular x 7 := by
  have next (j : Nat) (h : safe (idAt (O x j))) :
      ∃ d, 0<d ∧ d≤7 ∧ safe (idAt (O x (j+d))) := by
    obtain ⟨d,a,b,c⟩ := f j
    rw [←shift] at c
    refine ⟨d,a,b,?_⟩
    rw [←shift,(certainty (at_pos hx j) h c b).1]
    exact propagates h d
  intro t
  induction t with
  | zero => exact next 0 s
  | succ t ih =>
    obtain ⟨d,a,b,c⟩ := ih
    by_cases e : d=1
    · subst d; exact next (t+1) c
    exact ⟨d-1,by omega,by omega,by rw [show t+1+(d-1)=t+d by omega]; exact c⟩

theorem seven (hx : 0<x) (s : safe (idAt x)) (f : sevenLabels x) (e : idAt x=45 → ¬hit x 3) :
    Coded.Lychrel ten (T x) := by
  apply (Ordinary.equivalence ten _).mpr
  refine ⟨pos hx,fun t => ?_⟩
  change O (T x) t ≠ Ordinary.rev 10 (O (T x) t)
  rw [along]
  intro p
  obtain ⟨a,rfl⟩ := withinTen (t:=t) hx s (upgrade hx s f) (by decide) p
  exact e a p

end DecimalRead.Template.Spacing
