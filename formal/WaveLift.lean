import WaveStep

/-! Moving a cut 32 pairs inward and advancing the phase by four
preserves the local check, without any bound on the number of shifts. -/
namespace DecimalRead.Wave
open Guard.Budget (ten)
open Middle (pair)
open Refinement (Word)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def Frame.more (f : Frame) (r : Nat) : Frame := ⟨f.m+32*r,f.n,f.keep⟩

variable {t i j m x k n : Nat} {f g : Frame}

theorem Frame.past (f : Frame) (r : Nat) : (f.more r).stop=f.stop+32*r := by
  simp only [Frame.stop,Frame.more]
  omega

theorem Frame.same (f : Frame) (w : Word) (r : Nat) (h : 53≤i) :
    (f.more r).word (t+4*r) w (i+32*r) = f.word t w i := by
  simp only [Frame.word,Frame.more,(shifts t i h r).1,
    show (i+32*r<f.m+32*r) ↔ i<f.m by omega,
    show i+32*r-(f.m+32*r)=i-f.m by omega]

theorem gain_shift (t r : Nat) : e (t+4*r) = e t := by unfold e; omega

theorem Step.more (s : Step t f g j) (r : Nat) :
    Step (t+4*r) (f.more r) (g.more r) (j+32*r) := by
  have l := s.inside
  have a := s.prior
  have b := s.retained
  have c := s.shrink
  refine ⟨by omega,by change j+32*r<f.m+32*r; omega,
    by rw [(shifts t j l r).1]; exact s.reset,
    by rw [gain_shift]; change _≤g.m+32*r; omega, by rw [Frame.past,Frame.past]; omega,?_⟩
  intro w u low high start top along
  have z (i) : (f.more r).word (t+4*r) w (j+32*r+i) = f.word t w (j+i) := by
    rw [show j+32*r+i=j+i+32*r by omega,Frame.same _ _ _ (by omega)]
  rw [(shifts t j l r).2] at start
  have len : (f.more r).stop-(j+32*r)=f.stop-j := by rw [Frame.past]; omega
  rw [len] at top
  obtain ⟨v,ok,h⟩ := s.check w u low high start top (by
    intro i h
    rw [←z]
    exact along i (by rw [len];exact h))
  refine ⟨v,ok,?_⟩
  intro i h'
  rw [Frame.past,gain_shift] at h'
  rw [gain_shift,z,z,show t+4*r+1=t+1+4*r by omega,
    show j+32*r+(i+e t)=j+(i+e t)+32*r by omega,
    Frame.same _ _ _ (by omega)]
  exact h i (by omega)

/-- The two new sums at a join, written without alphabet codes. -/
def Allowed (a b : Nat) :=
  (a=6 ∧ b=10) ∨ (a=7 ∧ (b=3 ∨ b=4 ∨ b=7 ∨ b=8 ∨ b=11))

def Gate (r x : Nat) :=
  Known (6+4*r) (57+32*r) x ∧
  Allowed (pair ten x (57+32*r)) (pair ten x (58+32*r))

structure Join (t : Nat) (f : Frame) : Prop where
  phase : t%8=6
  kept : 57≤f.m
  depth : 59≤f.stop
  next : ∀ w, f.keep w → Allowed (f.word t w 57) (f.word t w 58)

theorem q_phase {s : Nat} (h : t%8=s%8) (i : Nat) : q t i=q s i := by
  simp only [q,cell,h]

theorem Join.more (z : Join t f) (r : Nat) (h : Fits (t+4*r) (f.more r) x) :
    Gate r x := by
  have a := z.phase
  have c := z.kept
  have d := z.depth
  have h' := fits_known h
  obtain ⟨w,u,b⟩ := h
  constructor
  · intro i l
    rw [h' i (by change i<f.m+32*r; omega)]
    exact q_phase (by omega) _
  · rw [b _ (by rw [Frame.past]; omega),b _ (by rw [Frame.past]; omega),
        Frame.same _ _ _ (by omega),Frame.same _ _ _ (by omega)]
    exact z.next w u

def Avoid (x n : Nat) := ∀ i, i<n → O x (i+1) ≠ Ordinary.rev 10 (O x (i+1))
def Alternating (t x n : Nat) := ∀ i, i<n → G (O x i) = e (t+i)

/-- Every nonsymbolic obligation is on an unshifted interval only. -/
def Segment (t n : Nat) (f : Frame) : Prop :=
  ∃ u : Nat → Frame, u 0=f ∧ Join (t+n) (u n) ∧
    ∀ i, i<n → ∃ j, Step (t+i) (u i) (u (i+1)) j

theorem Segment.run (s : Segment t n f) (r : Nat) (p : 0<x)
    (h : Fits (t+4*r) (f.more r) x) :
    Avoid x n ∧ Alternating t x n ∧ Gate r (O x n) := by
  obtain ⟨u,v,z,a⟩ := s
  have step (i : Nat) (l : i<n)
      (hit : Fits (t+i+4*r) ((u i).more r) (O x i)) :
      O x (i+1) ≠ Ordinary.rev 10 (O x (i+1)) ∧ G (O x i) = e (t+i) ∧
      Fits (t+(i+1)+4*r) ((u (i+1)).more r) (O x (i+1)) := by
    obtain ⟨j,w⟩ := a i l
    have out := advance (at_pos p i) hit (w.more r)
    rw [gain_shift,show t+i+4*r+1=t+(i+1)+4*r by omega] at out
    exact out
  have all (i) (l : i≤n) : Fits (t+i+4*r) ((u i).more r) (O x i) := by
    induction i with
    | zero => rw [v]; exact h
    | succ i ih => exact (step i l (ih (by omega))).2.2
  exact ⟨fun i l => (step i l (all i (by omega))).1,
         fun i l => (step i l (all i (by omega))).2.1,
         z.more r (all n (Nat.le_refl n))⟩

end DecimalRead.Wave
