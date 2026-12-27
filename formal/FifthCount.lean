import FifthStop

/-! No 22 consecutive gaps can all attain their respective budgets. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

/-- A suffix of consecutive best gaps in chronological order. -/
def Line (b r : Nat) (Y : Frame) (k : Nat) :=
  ∃ a : Nat → Frame, a k=Y ∧ ∀ i, i<k → Tight b r (a i) (a (i+1))

theorem Line.nil (X : Frame) : Line b r X 0 :=
  ⟨fun _ => X,rfl,by intro i h;omega⟩

theorem Line.add (a : Line b r X k) (e : Tight b r X Y) : Line b r Y (k+1) := by
  obtain ⟨f,rfl,A⟩ := a
  have upper : ¬k+1≤k := by omega
  refine ⟨fun i => if i≤k then f i else Y,by simp [upper],?_⟩
  intro i h
  by_cases l : i=k
  · simpa [l,upper] using e
  simpa [show i≤k by omega,show i+1≤k by omega] using A i (by omega)

theorem Line.short (w : Line b r X k) (band : Band b r) : k≤21 := by
  apply Nat.le_of_not_lt
  intro high
  obtain ⟨f,_,A⟩ := w
  have B (i : Nat) (lo : 1≤i) (hi : i≤20) : Edge b r (f i) (f (i+1)) := by
    have D := A (i-1) (by omega)
    rw [Nat.sub_add_cancel lo] at D
    exact D.inner (A i (by omega)) (A (i+1) (by omega)) band
  have S (i : Nat) (lo : 5≤i) (hi : i≤14) : Standard (f i) := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 4≤i by omega)
    rw [show i=j+4 by omega]
    exact middle band
      (B (j+0) (by omega) (by omega))
      (B (j+1) (by omega) (by omega))
      (B (j+2) (by omega) (by omega))
      (B (j+3) (by omega) (by omega))
      (B (j+4) (by omega) (by omega))
      (B (j+5) (by omega) (by omega))
      (B (j+6) (by omega) (by omega))
      (B (j+7) (by omega) (by omega))
      (B (j+8) (by omega) (by omega))
      (B (j+9) (by omega) (by omega))
      (B (j+10) (by omega) (by omega))
  have D (i : Nat) (lo : 5≤i) (hi : i≤13) : Span b r (f i) (f (i+1)) := by
    have prev := B (i-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤i)] at prev
    exact (B i (by omega) (by omega)).span band prev (B (i+1) (by omega) (by omega))
      (S (i) (by omega) (by omega)) (S (i+1) (by omega) (by omega))
  have C (i : Nat) (lo : 5≤i) (hi : i≤11) :
      ∃ p q, Fourth b r (f i).v (f (i+1)).v p ∧
        Pair b (r+2) (f i).w (f (i+1)).w p q := by
    have V := (B (i) (by omega) (by omega)).start.1.2.2.2
    have U := (B (i+1) (by omega) (by omega)).start.1.2.2.2
    have T := (B (i+2) (by omega) (by omega)).start.1.2.2.2
    exact ((D (i) (by omega) (by omega)).column band (D (i+1) (by omega) (by omega))
      (D (i+2) (by omega) (by omega)) V.1 U.1 T.1).fourth band V.2
  have W (i : Nat) (lo : 5≤i) (hi : i≤10) : Window b (f i).v 17 := by
    obtain ⟨_,_,F,_⟩ := C i lo (by omega)
    obtain ⟨_,_,G,_⟩ := C (i+1) (by omega) (by omega)
    have := F.window band
    have := G.window band
    unfold Window
    omega
  have P (i : Nat) (lo : 5≤i) (hi : i≤7) : Path b r (f i) (f (i+1)) := by
    obtain ⟨p,q,F,G⟩ := C i lo (by omega)
    obtain ⟨_,_,J,_⟩ := C (i+1) (by omega) (by omega)
    obtain ⟨_,_,K,_⟩ := C (i+2) (by omega) (by omega)
    have v := (K.shrink band (W (i+3) (by omega) (by omega))).1
    have w := (J.shrink band (W (i+2) (by omega) (by omega))).2 v.2
    exact ⟨p,q,F.track band w,G⟩
  exact noThree band (P 5 (by decide) (by decide)) (P 6 (by decide) (by decide))
    (P 7 (by decide) (by decide))

inductive Chain (b : Nat) : Frame → Nat → Nat → Prop
  | nil (x : Frame) : Chain b x 0 0
  | add {x y : Frame} {t m g : Nat} :
      Chain b x t g → Stretch b x y m → Chain b y (t+m+1) (g+1)

theorem Chain.bound (w : Chain b X t g) (band : Band b r) :
    ∃ k, Line b r X k ∧ 22*t+g≤(22*r+66)*g+22*credit X.toRim+k := by
  induction w with
  | nil => exact ⟨0,.nil _,by omega⟩
  | @add X Y t m g _ edge ih =>
    obtain ⟨k,s,ts⟩ := ih
    have cap := s.short band
    have cap' := cost edge.1 band
    by_cases best : m+1+credit X.toRim=r+3+credit Y.toRim
    · exact ⟨k+1,s.add ⟨m,edge,best⟩,by rw [Nat.mul_succ (22*r+66) g];omega⟩
    · exact ⟨0,.nil _,by rw [Nat.mul_succ (22*r+66) g];omega⟩
end MersenneRate
