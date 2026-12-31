import RefineGraph
import PalColumns

namespace DecimalRead.Refinement
open Guard.Budget (ten qBound hiBound)
open Middle (pair)
set_option maxHeartbeats 3000000
variable {x i d m h : Nat} {q : Word}

def Small (q : Word) (d : Nat) := ∀ i, i<d → q i<19

theorem column (q : Word) (h : Nat) (l : i<d) :
    carry q d h i = (q i + carry q d h (i+1))/10 := by
  unfold carry
  rw [show d-i=d-(i+1)+1 by omega,upFrom]

theorem small_down (s : Small q d) (l : i≤d) : down q i < 2 := by
  induction i with
  | zero => rw [down]; decide
  | succ i ih =>
    have := ih (by omega)
    have := s i l
    rw [down]
    omega

theorem small_up (s : Small q d) (b : h<2) (l : i≤d) :
    carry q d h i < 2 := by
  suffices ∀ r j, j+r=d → upFrom q h j r < 2 from this (d-i) i (by omega)
  intro r
  induction r with
  | zero => intro j _; exact b
  | succ r ih =>
    intro j p
    have := ih (j+1) (by omega)
    have := s j (by omega)
    rw [upFrom]
    omega

theorem flat (s : Small q d) (b : h<2) (a : aligned q d h)
    (e : carry q d h 0=0) (l : i<d) : q i<10 := by
  suffices ∀ j, j≤d → down q j=0 ∧ carry q d h j=0 by
    have u := (this i (by omega)).2
    rw [column q h l] at u
    omega
  intro j k
  induction j with
  | zero => exact ⟨rfl,e⟩
  | succ j ih =>
    obtain ⟨r,t⟩ := ih (by omega)
    have z := a j k
    simp only [right,left,r,e,Nat.not_lt_zero,↓reduceIte,Nat.sub_zero] at z
    have u := small_up s b k
    rw [column q h k] at t
    rw [down,r]
    omega

theorem growing (s : Small q d) (b : h<2) (a : aligned q d h)
    (e : carry q d h 0=1) (l : i<d) : q i=0 ∨ q i=11 := by
  induction i with
  | zero =>
    have z := a 0 l
    simp only [left,right,down,e,show 0 < 1 by decide,↓reduceIte,Nat.add_zero] at z
    have := s 0 l
    have := small_up s b (i:=0+1) l
    rw [column q h l] at e
    omega
  | succ i ih =>
    have u := ih (by omega)
    have z := a (i+1) l
    simp only [left,right,e,show ¬i+1<1 by omega,↓reduceIte,
      Nat.add_sub_cancel,down] at z
    have := s (i+1) l
    have := small_down s (i:=i) (by omega)
    have := small_up s b (i:=i+1) (by omega)
    have := small_up s b (i:=i+1+1) l
    have := column q h (i:=i+1) l
    have v : q (i+1)%10 = carry q d h (i+1) := by
      rcases u with u|u
      · rw [u,show (0+down q i)/10=0 by omega] at z
        omega
      rw [u,show (11+down q i)/10=1 by omega] at z
      have y : q (i+1) % 10 ≤ 9 := by omega
      omega
    by_cases r : carry q d h (i+1)=0 <;> omega

/-- Once the visible part covers the first half of the true input, even
an arbitrary carry at the cut cannot fabricate a one-step alignment. -/
theorem enough (hx : 0<x) (s : Small q d) (b : h<2) (a : aligned q d h)
    (c : W x≤2*d) (same : ∀ i, i<d → 2*i<W x → q i=pair ten x i) :
    T x = Ordinary.rev 10 (T x) := by
  have cover (j : Nat) (l : j<W x) : ∃ i, i<d ∧ q i=pair ten x j := by
    by_cases r : 2*j<W x
    · exact ⟨j,by omega,same j (by omega) r⟩
    refine ⟨W x-1-j,by omega,?_⟩
    exact (same _ (by omega) (by omega)).trans (PalSteps.reflectPair ten l)
  apply Eq.symm
  apply (PalSteps.landing (hb:=ten) (by decide) hx).mpr
  have := small_up s b (i:=0) (Nat.zero_le _)
  by_cases e : carry q d h 0=0
  · left
    intro j l
    obtain ⟨i,r,v⟩ := cover j l
    rw [←v]
    exact flat s b a e r
  right
  intro j l
  obtain ⟨i,r,v⟩ := cover j l
  rw [←v]
  exact growing s b a (by omega) r

theorem half_iff (hx : 0<x) (c : W x≤2*d) :
    T x = Ordinary.rev 10 (T x) ↔ ∃ h, h<2 ∧ aligned (read x d) d h := by
  constructor
  · intro p
    exact ⟨_,hiBound x d,marked hx p d⟩
  rintro ⟨h,b,a⟩
  exact enough hx (fun i l => by rw [inside x l]; exact qBound x i) b a c
    (fun _ l _ => inside x l)

end DecimalRead.Refinement
