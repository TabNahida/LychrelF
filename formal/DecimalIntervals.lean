import DecimalStretches

/-!
A window of extreme sums can be pulled back toward the rim. At a
growing step its first index moves left by one. At a level step the
window must already be constant. If the pullback stops, an entire
interval of active sums has appeared.
-/
namespace DecimalRoots
open Ordinary (orbit)
variable {x n j l r t : Nat}

def Room (x j l : Nat) := 2*(j+l)+2 ≤ W x

def Solid (x j l : Nat) :=
  ∃ a, Fixed a ∧ ∀ u, u<l → Q x (j+u) = a

def Inert (x j l : Nat) :=
  ∀ u, u<l → Fixed (Q x (j+u))

def Live (x j l : Nat) :=
  ∀ u, u<l → Active (Q x (j+u))

def Available (x i : Nat) :=
  2 ≤ i ∧ 2*i+4 ≤ W x ∧ Active (Q x i)

def Many (x r : Nat) :=
  ∃ f : Nat → Nat, (∀ i, i < r → Available x (f i)) ∧
     ∀ i j, i < j → j < r → f i < f j

theorem solid_inert (h : Solid x j l) : Inert x j l := by
  obtain ⟨a,fa,u⟩ := h
  intro i il
  rwa [u i il]

theorem interval (room : Room x j (r+2)) (live : Live x j (r+2)) : Many x r := by
  refine ⟨fun i => j+(i+2),?_,?_⟩
  · intro i il
    dsimp only
    unfold Room at room
    exact ⟨by omega,by omega,live (i+2) (by omega)⟩
  · intro i k ik _
    dsimp only
    omega

theorem uniform
    (edge : ∀ i, i+1<l → kind (Q x (j+i)) = kind (Q x (j+(i+1)))) :
    Solid x j l ∨ Live x j l := by
  have h (i : Nat) (v : i<l) : kind (Q x j) = kind (Q x (j+i)) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (edge i v)
  by_cases f : Fixed (Q x j)
  · refine Or.inl ⟨Q x j,f,?_⟩
    intro u hu
    have e := h u hu
    unfold Fixed at f
    unfold kind at e
    split at e <;> split at e <;> try omega
    all_goals split at e <;> try omega
    all_goals split at e <;> omega
  · apply Or.inr
    intro u hu
    have e := h u hu
    have := qb x (j+u)
    unfold Fixed at f
    unfold kind at e
    unfold Active
    split at e <;> try omega
    all_goals split at e <;> try omega
    all_goals split at e <;> try omega
    all_goals split at e <;> omega

theorem back (p : 0 < x) (pos : 0 < l) (room : Room (T x) j l)
    (inert : Inert (T x) j l) (flat : E x = 0 → Solid (T x) j l) :
    ∃ a, j = a+E x ∧ Room x a l ∧ (Solid x a l ∨ Live x a l) := by
  have w := plus x p
  have e := eb x
  have rim : E x ≤ j := by
    by_cases jj : j = 0
    · subst j
      by_cases z : E x = 1
      · have u : H (T x) 0 = 1 := (Middle.grows ten x p).2 z
        have f := inert 0 pos
        have := wl (T x) 0
        unfold Fixed at f
        simp only [Nat.add_zero,total] at f
        omega
      · omega
    · omega
  obtain ⟨a,ha⟩ : ∃ a, j=a+E x := ⟨j-E x,by omega⟩
  have fit : Room x a l := by unfold Room at *; omega
  refine ⟨a,ha,fit,uniform ?_⟩
  intro i il
  rw [← Nat.add_assoc]
  have v : a+i+1 < W x := by unfold Room at fit; omega
  by_cases z : E x = 1
  · apply shifted v z
    rw [show a+i+1=j+i by omega]
    exact inert i (by omega)
  · have z0 : E x = 0 := by omega
    obtain ⟨b,bf,be⟩ := flat z0
    apply level v z0
    · rw [show a+i=j+i by omega, be _ (by omega)]
      exact bf
    · rw [show a+i+1=j+(i+1) by omega,show a+i=j+i by omega,be _ (by omega),be _ il]

abbrev O (x : Nat) := orbit 10 x

theorem ow (x t : Nat) (p : 0<x) : 0 < O x t :=
  (Ordinary.increasing ten p t).1

theorem succ (x t : Nat) : O x (t+1) = T (O x t) := rfl

theorem pull (p : 0 < x) (no : ∀ s, s≤t → ¬ Many (O x s) r)
    (room : Room (O x t) j (r+2)) (solid : Solid (O x t) j (r+2)) :
    W (O x t) ≤ W x + j := by
  induction t generalizing j with
  | zero => change W x ≤ _; omega
  | succ t ih =>
    rw [succ] at room solid ⊢
    have h := ow x t p
    obtain ⟨a,eq,fit,alt⟩ := back h (by omega) room (solid_inert solid) (fun _ => solid)
    rcases alt with s|act
    · have u := ih (fun z hz => no z (by omega)) fit s
      have := plus (O x t) h
      omega
    · exact (no t (by omega) (interval fit act)).elim

theorem gap (p : 0 < x) (no : ∀ s, s≤t+1 → ¬ Many (O x s) r)
    (rise : E (O x t) = 1)
    (room : Room (O x (t+1)) j (r+2)) (inert : Inert (O x (t+1)) j (r+2)) :
    W (O x (t+1)) ≤ W x + j := by
  rw [succ] at room inert ⊢
  have h := ow x t p
  obtain ⟨a,eq,fit,alt⟩ := back h (by omega) room inert (by omega)
  rcases alt with s|act
  · have u := pull p (fun z hz => no z (by omega)) fit s
    have := plus (O x t) h
    omega
  · exact (no t (by omega) (interval fit act)).elim

def span (r : Nat) := 2+r*(r+2)

theorem harvest (p : 0 < x) (rise : E (O x t) = 1)
    (size : 2*span r+2 ≤ W (O x (t+1)))
    (earlier : W x + span r ≤ W (O x (t+1))) :
    ∃ s, s≤t+1 ∧ Many (O x s) r := by
  apply Classical.byContradiction
  intro absent
  have no (s : Nat) (u : s≤t+1) : ¬ Many (O x s) r :=
    fun g => absent ⟨s,u,g⟩
  let first := fun i : Nat => 2+i*(r+2)
  have ordered (i k : Nat) (ik : i<k) : first i+(r+2) ≤ first k := by
    have z := Nat.mul_le_mul_right (r+2) (show i+1 ≤ k by omega)
    rw [Nat.succ_mul] at z
    unfold first
    omega
  have each (i : Nat) (v : i<r) :
      ∃ u, u<r+2 ∧ Active (Q (O x (t+1)) (first i+u)) := by
    apply Classical.byContradiction
    intro none
    have z : first i+(r+2) ≤ span r := ordered i r v
    have room : Room (O x (t+1)) (first i) (r+2) := by unfold Room; omega
    have u := gap p no rise room
    have inert : Inert (O x (t+1)) (first i) (r+2) := by
      intro b hb
      have ne : ¬ Active (Q (O x (t+1)) (first i+b)) := fun y => none ⟨b,hb,y⟩
      have := qb (O x (t+1)) (first i+b)
      unfold Active at ne
      unfold Fixed
      omega
    have := u inert
    omega
  let f (i : Nat) := if h : i<r then first i + Classical.choose (each i h) else 0
  apply no (t+1) (Nat.le_refl _)
  refine ⟨f,?_,?_⟩
  · intro i hi
    obtain ⟨lt,act⟩ := Classical.choose_spec (each i hi)
    have z : first i+(r+2) ≤ span r := ordered i r hi
    have : 2 ≤ first i := by unfold first; omega
    simp only [f,dite_eq_left hi]
    exact ⟨by omega,by omega,act⟩
  · intro i k ik kr
    have ir : i<r := by omega
    have := (Classical.choose_spec (each i ir)).1
    have := ordered i k ik
    simp only [f,dite_eq_left ir,dite_eq_left kr]
    omega

#print axioms harvest
end DecimalRoots
