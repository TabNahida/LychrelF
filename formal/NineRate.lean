import NineCount

/-! The data field of a node stores a finite list of lower bounds in
radix 10^30. Entry i concerns i pairs around the centre. The last entry
also satisfies the weighted growth inequality. No eigensolver, limiting
argument, completeness of the graph, or asymptotic rounding is used. -/
namespace Nine
open PellMiddle
open Coded (value mirrorSum)
open Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
variable {x : Node} {r p b' d n t u : Nat} {es : Edges} {R : Node → Prop}

def entry (i : Nat) (x : Node) := x.data / (10^30)^i % (10^30)

def initial (r : Nat) (x : Node) := entry 0 x ≤ count r x

theorem none (r : Nat) (h : entry 0 x = 0) : initial r x := by
  unfold initial; rw [h]; exact Nat.zero_le _

private theorem nonempty {w : W} {P : W → Prop} (h : P w) (s : w.length ≤ 1) :
    1 ≤ tally w.length P := by
  cases w with
  | nil => simp [tally,h]
  | cons i w =>
    have : w=[] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at s; omega)
    subst w
    rw [show ([i] : W).length = 1 by rfl,tally]
    have e (l : List D) (m : i ∈ l) :
        1 ≤ (l.map fun j => if P [j] then 1 else 0).sum := by
      induction l with
      | nil => cases m
      | cons j l ih =>
        rw [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp m with rfl|e
        · simp [h]
        · exact Nat.le_add_left_of_le (ih e)
    exact e _ (List.mem_finRange i)

def literal : Nat → Nat → W → List W → Bool
  | 0, _, w, _ => value w == 0
  | _+1, _, _, [] => false
  | t+1, u, w, v::vs =>
      (v.length == w.length) &&
      (mirrorSum w + a u == b u*scale w+value v) &&
      literal t (u/64) (saved u ++ v) vs

private theorem valid {w : W} {vs : List W} (h : literal t u w vs = true) :
    route t u w := by
  induction t generalizing u w vs with
  | zero => simpa only [literal,beq_iff_eq,route] using h
  | succ t ih =>
    cases vs with
    | nil => simp [literal] at h
    | cons v vs =>
      simp only [literal,Bool.and_eq_true,beq_iff_eq] at h
      exact ⟨_,⟨v,h.1.1,h.1.2,rfl⟩,ih h.2⟩

theorem base (x : Node) (u : Nat) (w : W) (vs : List W)
    (e : entry 0 x = 1 ∧ u ∈ x.states ∧ w.length=r ∧ r ≤ 1 ∧ literal 9 u w vs=true) :
    initial r x := by
  have a0 : accepts x w := ⟨_,e.2.1,valid e.2.2.2.2⟩
  have f := nonempty a0 (by omega)
  rw [e.2.2.1] at f
  unfold initial; rw [e.1]; exact f

def seedTest (x : Node) (es : Edges) : Nat → Bool
  | 0 => true
  | d+1 => decide (entry (d+1) x ≤ score (entry d) es) && seedTest x es d

def verify (x : Node) (es : Edges) (d p b' : Nat) : Bool :=
  good x 0 es && seedTest x es d &&
    decide (p*entry d x ≤ b'*score (entry d) es)

def Closed (r d p b' : Nat) (R : Node → Prop) (x : Node) :=
  initial r x ∧ ∃ es, along R es ∧ verify x es d p b' = true

theorem certify (es : Edges) (s : initial r x) (c : along R es)
    (v : verify x es d p b'=true) : Closed r d p b' R x := ⟨s,es,c,v⟩

private theorem seed_le (v : seedTest x es d = true) (j : Nat) (h : j < d) :
    entry (j+1) x ≤ score (entry j) es := by
  induction d with
  | zero => omega
  | succ d ih =>
    simp only [seedTest,Bool.and_eq_true,decide_eq_true_eq] at v
    by_cases e : j=d
    · exact e.symm ▸ v.1
    · exact ih v.2 (by omega)

theorem first (h : ∀ x, R x → Closed r d p b' R x) (j : Nat) (size : j ≤ d) :
    ∀ x, R x → entry j x ≤ count (r+2*j) x := by
  induction j with
  | zero => exact fun x e => (h x e).1
  | succ j ih =>
    intro x e
    obtain ⟨_,es,c,v⟩ := h x e
    simp only [verify,Bool.and_eq_true] at v
    rw [Nat.mul_succ,← Nat.add_assoc]
    have s := weighted (f:=entry j) (p:=1) (b:=1) (n:=r+2*j) v.1.1 c
      (fun y z => by simpa using ih (by omega) y z)
    simp only [Nat.one_mul] at s
    exact Nat.le_trans (seed_le v.1.2 j size) s

theorem rate (h : ∀ x, R x → Closed r d p b' R x) (n : Nat) :
    ∀ x, R x → p^n*entry d x ≤ b'^n*count (r+2*d+2*n) x := by
  induction n with
  | zero => simpa using first h d (Nat.le_refl d)
  | succ n ih =>
    intro x e
    obtain ⟨_,es,c,v⟩ := h x e
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at v
    have g := weighted v.1.1 c ih
    rw [Nat.mul_succ 2 n,← Nat.add_assoc,Nat.pow_succ,Nat.pow_succ b']
    calc
      _ = p^n*(p*entry d x) := Nat.mul_assoc ..
      _ ≤ p^n*(b'*score (entry d) es) := Nat.mul_le_mul_left _ v.2
      _ = b'*(p^n*score (entry d) es) := Nat.mul_left_comm ..
      _ ≤ b'*(b'^n*count (r+2*d+2*n+2) x) := Nat.mul_le_mul_left _ g
      _ = _ := by ac_rfl

end Nine
