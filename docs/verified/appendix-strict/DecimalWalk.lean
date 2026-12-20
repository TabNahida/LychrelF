import DecimalDual

/-! There are two cases. The alternating pair is handled by FourPhase.no_entry.
    The other six digits lead to one directed triangle or its complement. -/
namespace FourPhase
open Graph

def carryBit (d : Nat) := 2*d/10
def twice (d : Nat) := 2*d - 9*carryBit d
def fourth (d : Nat) := twice (twice (twice (twice d)))

def bulk (d : Nat) : Cut :=
  let e := carryBit d
  let f := carryBit (twice d)
  let g := carryBit (twice (twice d))
  let h := carryBit (twice (twice (twice d)))
  ⟨e,e,f,f,g,g,h,fourth d + 1 - h⟩

theorem tape_bulk (r : Tape) (s : Int) :
    r.cut s r.K = bulk (r.d s) ∧ r.d (s+4) = fourth (r.d s) := by
  have move (u : Int) : r.d (u+1) = twice (r.d u) := by
    have := r.advance u
    unfold twice carryBit
    omega
  have a := move s
  have b := move (s+1)
  have c := move (s+2)
  have d := move (s+3)
  rw [show s+1+1=s+2 by omega,a] at b
  rw [show s+2+1=s+3 by omega,b] at c
  rw [show s+3+1=s+4 by omega,c] at d
  have stable (u : Int) := r.steady u (Nat.le_refl _)
  refine ⟨?_,d⟩
  rw [Tape.cut,(stable s).1,(stable s).2.1,(stable (s+1)).1,(stable (s+1)).2.1,
      (stable (s+2)).1,(stable (s+2)).2.1,(stable (s+3)).1,(stable (s+3)).2.1,
      (r.middle (s+4) r.K (by unfold Tape.K; omega)).2,a,b,c,d]
  rfl

def Triangle (g : Book) (a b c : Nat) : Prop :=
  Arc.mk (bulk 1) b ∈ (get g a).arcs ∧ Arc.mk (bulk 7) c ∈ (get g b).arcs ∧
  Arc.mk (bulk 4) a ∈ (get g c).arcs

def point (a b c d : Nat) := if d = 1 then a else if d = 7 then b else c

theorem single {f : Int → Nat} (h : ∀ t, f (t+1) = f t) (k : Int) : f k = f 0 := by
  have up (s : Int) (n : Nat) : f (s+n) = f s := by
    induction n with
    | zero => simp
    | succ n ih => rw [Int.natCast_succ,← Int.add_assoc,h,ih]
  by_cases pos : 0 ≤ k
  · simpa [Int.toNat_of_nonneg pos] using up 0 k.toNat
  · have h := up k (-k).toNat
    rw [show k + ↑(-k).toNat = 0 by omega] at h
    exact h.symm

theorem cycle_cases (d : Nat) (r : 0 < d ∧ d < 9) :
    fourth d % 3 = d % 3 ∧ (d%3 = 0 → fourth d = d) ∧ Legal (bulk d) := by
  have cases : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> rw [h] <;> unfold Legal <;> decide

theorem anchors {g : Book} {a b c : Nat} (tr : Triangle g a b c)
    (d : Nat) (r : 0 < d ∧ d < 9) (m : d%3 = 1) :
    Arc.mk (bulk d) (point a b c (fourth d)) ∈ (get g (point a b c d)).arcs := by
  have v : d=1 ∨ d=4 ∨ d=7 := by omega
  rcases v with rfl|rfl|rfl
  · exact tr.1
  · exact tr.2.2
  · exact tr.2.1

theorem anti {g : Book} {a b c : Nat} (tr : Triangle g a b c)
    (d : Nat) (r : 0 < d ∧ d < 9) (m : d%3 = 2) :
    Arc.mk (dual (bulk d)) (point a b c (9-fourth d)) ∈ (get g (point a b c (9-d))).arcs := by
  have v : d=2 ∨ d=5 ∨ d=8 := by omega
  rcases v with rfl|rfl|rfl
  · exact tr.2.1
  · exact tr.2.2
  · exact tr.1

theorem all_middles {g : Book} {a b c : Nat} (valid : Valid g) (tr : Triangle g a b c)
    (d : Int → Nat) (pos : ∀ k, 0 < d k ∧ d k < 9)
    (step : ∀ k, d (k+1) = fourth (d k)) (n : Nat) :
    ¬ Path n (flat outside) (fun k => bulk (d k)) := by
  intro p
  have mod (k : Int) : d k%3 = d 0%3 :=
    single (f:=fun s => d s%3) (fun s => by
      rw [step]; exact (cycle_cases _ (pos s)).1) k
  have cases : d 0 % 3 = 0 ∨ d 0 % 3 = 1 ∨ d 0 % 3 = 2 := by omega
  rcases cases with m|m|m
  · have const (k) : d k = d 0 :=
      single (fun s => (step s).trans ((cycle_cases _ (pos s)).2.1 ((mod s).trans m))) k
    have same : (fun k => bulk (d k)) = flat (bulk (d 0)) := funext fun k => congrArg bulk (const k)
    rw [same] at p
    have := pos 0
    have v : d 0 = 3 ∨ d 0 = 6 := by omega
    rcases v with u|u <;> rw [u] at p
    · exact (no_entry n).1 p
    · exact (no_entry n).2 p
  · apply excludes valid (Or.inl rfl) _ p
    refine ⟨fun s => point a b c (d s),fun s => ?_⟩
    dsimp only
    rw [step]
    exact anchors tr _ (pos s) ((mod s).trans m)
  · have mirror := path_dual p (fun s => (cycle_cases _ (pos s)).2.2)
    apply excludes valid (c:=other) (Or.inr rfl) _ mirror
    refine ⟨fun s => point a b c (9-d s),fun s => ?_⟩
    dsimp only
    rw [step]
    exact anti tr _ (pos s) ((mod s).trans m)

theorem sharp {g : Book} {a b c : Nat} (valid : Valid g) (tr : Triangle g a b c)
    (r : Tape) (h : Nat) : ¬ r.Cycle (4*h) h := by
  intro cyc
  obtain ⟨s,w⟩ := r.origin cyc
  let d := fun k => r.d (s+4*k)
  have step (k : Int) : d (k+1) = fourth (d k) := by
    unfold d
    rw [show s+4*(k+1) = (s+4*k)+4 by omega]
    exact (tape_bulk r _).2
  apply all_middles valid tr d (fun k => r.nonextreme _ cyc) step r.K
  have eq : (fun k => bulk (d k)) = r.strip s r.K :=
    funext fun k => (tape_bulk r (s+4*k)).1.symm
  rw [eq]
  exact r.to_path s cyc w _

#print axioms FourPhase.tape_bulk
#print axioms FourPhase.all_middles
#print axioms FourPhase.sharp
end FourPhase
