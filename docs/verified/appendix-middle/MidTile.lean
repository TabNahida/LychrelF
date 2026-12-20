import MidLanguage

/-!
A direct description by the positions of the blocks. The set of
positions is finite, contains zero, and has successive differences at
least the length of the pattern including any required trailing zeros.
At offset j read the pattern of the most recent block, extended by zeros.
-/
namespace FourPhase.Middle
open Early
abbrev Markers := Nat → Prop
def Last (s : Markers) (j i : Nat) :=
  s i ∧ i ≤ j ∧ ∀ h, i < h → h ≤ j → ¬s h

def Tiled (p : List Nat) (f : Seq) :=
  ∃ s : Markers, s 0 ∧ (∃ k, ∀ j, k ≤ j → ¬s j) ∧
    (∀ i j, s i → s j → i < j → i+p.length ≤ j) ∧
    (∀ j i, Last s j i → f j = p[j-i]?.getD 0)

variable {s : Markers} {p : List Nat} {f : Seq}

theorem latest (a : s 0) (j : Nat) : ∃ i, Last s j i := by
  induction j with
  | zero => exact ⟨0,a,Nat.le_refl _,fun _ _ _ => by omega⟩
  | succ j ih =>
    obtain ⟨i,u,v,w⟩ := ih
    by_cases m : s (j+1)
    · exact ⟨j+1,m,Nat.le_refl _,fun _ _ _ => by omega⟩
    · refine ⟨i,u,by omega,fun h e d => ?_⟩
      by_cases l : h ≤ j
      · exact w _ e l
      · rw [show h=j+1 by omega]; exact m

theorem unique_last {i j k : Nat} (a : Last s j i) (b : Last s j k) : i = k := by
  rcases Nat.lt_trichotomy i k with h|h|h
  · exact (a.2.2 k h b.2.1 b.1).elim
  · exact h
  · exact (b.2.2 i h a.2.1 a.1).elim

theorem capped (p : List Nat) (d : Nat) :
    p[min p.length d]?.getD 0 = p[d]?.getD 0 := by
  by_cases b : d ≤ p.length
  · rw [Nat.min_eq_right b]
  · rw [Nat.min_eq_left (by omega),List.getElem?_eq_none (Nat.le_refl _),
        List.getElem?_eq_none (by omega : p.length ≤ d)]

theorem to_blocks (g : 0 < p.length) (t : Tiled p f) : Blocks p f := by
  obtain ⟨s,a,⟨k,b⟩,c,d⟩ := t
  let r := fun j => Classical.choose (latest a j)
  have e (j : Nat) : Last s j (r j) := Classical.choose_spec (latest a j)
  let u (j : Nat) := min p.length (j-r j)
  refine ⟨u,?_,⟨k+p.length,?_⟩,?_⟩
  · simp [u]
  · intro j h
    have z : r j < k := by
      exact Nat.lt_of_not_ge (fun l => b (r j) l (e j).1)
    exact Nat.min_eq_left (by omega)
  · intro j
    have z := e j
    have v : f j = p[u j]?.getD 0 := by rw [d _ _ z,← capped p (j-r j)]
    rw [ideal,ite_eq_left v]
    by_cases m : s (j+1)
    · have h := c _ _ z.1 m (by have := z.2.1; omega)
      have r1 : r (j+1) = j+1 :=
        unique_last (e _) ⟨m,Nat.le_refl _,fun _ _ _ => by omega⟩
      have h1 : ¬u j + 1 < p.length := by unfold u; omega
      rw [ite_eq_right h1]
      simp [u,r1]
    · have r1 : r (j+1) = r j := by
        refine unique_last (e _) ⟨z.1,by have := z.2.1; omega,fun i l h => ?_⟩
        by_cases x : i ≤ j
        · exact z.2.2 _ l x
        · rw [show i=j+1 by omega]; exact m
      have := z.2.1
      split <;> simp only [List.mem_cons,List.not_mem_nil,u,r1] at * <;> omega

theorem from_blocks (g : 0 < p.length) (t : Blocks p f) : Tiled p f := by
  obtain ⟨u,a,⟨k,b⟩,c⟩ := t
  have data (j : Nat) :
      f j = p[u j]?.getD 0 ∧
      (if u j+1 < p.length then u (j+1) = u j + 1 else u (j+1)=0 ∨ u (j+1)=p.length) := by
    have z := c j
    unfold ideal at z
    split at z
    · refine ⟨by assumption,?_⟩
      split at z <;> simp_all only [List.mem_cons,List.not_mem_nil,or_false,
       ite_true,ite_false]
    · contradiction
  let s (i : Nat) := u i = 0
  have track (i d : Nat) (h : s i) (l : d < p.length) : u (i+d) = d := by
    induction d with
    | zero => exact h
    | succ d ih =>
      have z := (data (i+d)).2
      rw [ih (by omega),ite_eq_left l] at z
      exact z
  refine ⟨s,a,⟨k,fun j h => by unfold s; rw [b _ h]; omega⟩,?_,?_⟩
  · intro i j hi hj l
    by_cases r : j-i < p.length
    · have z := track i (j-i) hi r
      rw [show i+(j-i)=j by omega] at z
      unfold s at hj; omega
    · omega
  · intro j i last
    have run (r : Nat) (l : i ≤ r) (e : r ≤ j) : u r = min p.length (r-i) := by
      induction r with
      | zero =>
        have z : u i = 0 := last.1
        rw [show i=0 by omega] at z; omega
      | succ r ih =>
        by_cases v : r < i
        · have z : u i = 0 := last.1
          rw [show i=r+1 by omega] at z; omega
        · have q := ih (by omega) (by omega)
          have t : u (r+1) ≠ 0 := last.2.2 (r+1) (by omega) e
          have m := (data r).2
          split at m <;> omega
    rw [(data j).1,run _ last.2.1 (Nat.le_refl _),capped]

#print axioms FourPhase.Middle.from_blocks
#print axioms FourPhase.Middle.to_blocks
end FourPhase.Middle
