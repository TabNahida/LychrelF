import RefineWitness

namespace DecimalRead.Refinement
open Guard.Budget (ten)
variable {x y n m t d e : Nat}
set_option maxHeartbeats 3000000

def NoVisits (x n : Nat) := ∀ i, i<n → ¬Hit x (i+1)
def Delay (x d n : Nat) := ∀ y, Prefix x d y → NoVisits y n
def First (x t : Nat) := 0<t ∧ Hit x t ∧ NoVisits x (t-1)
def Minimum (x d t : Nat) :=
  Delay x d (t-1) ∧ ∀ w, 2*d≤w → ∃ y, Prefix x d y ∧ W y=w ∧ First y t

theorem longer (h : Delay x d n) (u : d≤e) : Delay x e n := by
  rintro y ⟨a,b,c⟩
  apply h y
  refine ⟨a, by omega, ?_⟩
  rw [← shorter y u,← shorter x u,c]

/-- A delay promised for every long enough completion always transfers
back to the original, even when it is too short to be a completion. -/
theorem original (hx : 0<x) (h : Delay x d n) : NoVisits x n := by
  let w := 2*d + 2*W x + n
  obtain ⟨y,p,b,c,r⟩ := repeated hx (d:=d) (n:=n) (w:=w) (by unfold w; omega)
    (by unfold w; omega)
  intro i l a
  exact h y ⟨p,by unfold w at b;omega,c⟩ i l ((r (i+1) l).mpr a)

theorem exact_delay (hx : 0<x) (r : threshold x n≤d) :
    Delay x d n ↔ NoVisits x n := by
  refine ⟨original hx,?_⟩
  rintro h y ⟨p,_,e⟩ i l a
  exact h i l ((possible_iff hx r l).mp (possible_of_hit p e a))

theorem stable (hx : 0<x) (first : First x t) (r : threshold x t≤d) :
    Minimum x d t := by
  obtain ⟨p,a,b⟩ := first
  have l : threshold x (t-1)≤d := by unfold threshold at *; omega
  refine ⟨(exact_delay hx l).mpr b,?_⟩
  intro w u
  obtain ⟨y,c,sz,h⟩ := exact_times hx r u
  have z := (h (t-1) (by omega)).1
  rw [Nat.sub_add_cancel p] at z
  exact ⟨y,c,sz,p,z.mpr a,(exact_delay hx l).mpr b y c⟩

theorem all_positive (hx : 0<x) :
    Coded.Lychrel ten (T x) ↔ ∀ n, NoVisits x n := by
  rw [all_times hx]
  exact forall_congr' (fun n => complete hx (Nat.le_refl _))

/-- With one fixed positive integer, arbitrary delays among its padded
prefixes suffice. A sequence of unrelated starting integers does not. -/
theorem unbounded (hx : 0<x) :
    Coded.Lychrel ten (T x) ↔ ∀ n, ∃ d, Delay x d n := by
  rw [all_positive hx]
  exact ⟨fun a n => ⟨_,(exact_delay hx (Nat.le_refl _)).mpr (a n)⟩,
    fun h n => by obtain ⟨_,p⟩ := h n; exact original hx p⟩

/-- Either the earliest attainable time stabilizes, or even a linear
horizon is guaranteed at every sufficiently deep cut. -/
theorem alternative (hx : 0<x) :
    (∃ t, First x t ∧ ∀ d, threshold x t≤d → Minimum x d t) ∨
    (Coded.Lychrel ten (T x) ∧ ∀ d, W x + 3 ≤ d →
      Delay x d ((5*(d-W x-3)+7-initialFee x)/3)) := by
  classical
  by_cases z : ∃ t, First x t
  · obtain ⟨t,p⟩ := z
    exact .inl ⟨t,p,fun _ => stable hx p⟩
  have clean : ∀ n, NoVisits x n := by
    intro n
    induction n with
    | zero => intro i l; omega
    | succ n ih =>
      intro i l
      by_cases h : i=n
      · subst i
        exact fun p => z ⟨n+1,by omega,p,ih⟩
      exact ih i (by omega)
  refine .inr ⟨(all_positive hx).mpr clean,?_⟩
  intro d r
  let j := (5*(d-W x-3)+7-initialFee x)/3
  by_cases u : j=0
  · change Delay x d j
    rw [u]
    intro y _ i l; omega
  apply (exact_delay hx _).mpr (clean j)
  unfold threshold j
  unfold j at u
  omega

theorem for196 :
    Coded.Lychrel ten (T 196) ↔ ∀ d, 6≤d → Delay 196 d (1+5*(d-6)/3) := by
  constructor
  · intro h d z
    have u : threshold 196 (1+5*(d-6)/3)≤d := by rw [threshold196];omega
    exact (exact_delay (by decide) u).mpr ((all_positive (by decide)).mp h _)
  intro h
  apply (all_positive (by decide)).mpr
  intro n i l
  exact original (by decide) (h (6+n) (by omega)) i (by omega)

theorem strict196 :
    Coded.Lychrel ten 196 ↔ ∀ d, 6≤d → Delay 196 d (1+5*(d-6)/3) := by
  rw [← for196, Ordinary.equivalence, Ordinary.equivalence]
  constructor
  · rintro ⟨h,a⟩
    refine ⟨pos h,fun k => ?_⟩
    change O (T 196) k ≠ Ordinary.rev 10 (O (T 196) k)
    rw [along]
    exact a (k+1)
  · rintro ⟨_,a⟩
    refine ⟨by decide,?_⟩
    intro k
    cases k with
    | zero => decide +kernel
    | succ k =>
      have z := a k
      change O (T 196) k ≠ Ordinary.rev 10 (O (T 196) k) at z
      rw [along] at z
      exact z

end DecimalRead.Refinement
