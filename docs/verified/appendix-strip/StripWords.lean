import StripTrail

/-! A placement is a finite nonempty string of copies of 10001.
The number of zeros strictly between successive copies is 19 or
at least 21. The remaining tail consists entirely of zeros. -/
namespace FourPhase.Strip
open Prefix Early
def Zeroes (f : Seq) (i k : Nat) := ∀ j, i ≤ j → j < i+k → f j=0
def Block (f : Seq) (i : Nat) := Matches f i [1,0,0,0,1]

inductive Placement (f : Seq) : Nat → Prop where
  | last {i} : Block f i → ZeroFrom f (i+5) → Placement f i
  | more {i k} : Block f i → (k=19 ∨ 21≤k) → Zeroes f (i+5) k →
      Placement f (i+5+k) → Placement f i

def Later (f : Seq) (i : Nat) :=
  ZeroFrom f i ∨ ∃ k, 0 < k ∧ Zeroes f i k ∧ Placement f (i+k)

variable {f : Seq} {i j k m d : Nat}

theorem break_word (f : Seq) (i : Nat) (l r : List Nat) :
    Matches f i (l++r) ↔ Matches f i l ∧ Matches f (i+l.length) r := by
  unfold Matches
  rw [List.length_append]
  constructor
  · intro h
    have x := congrArg (List.take l.length) h
    have y := congrArg (List.drop l.length) h
    rw [take_part _ _ (by omega),List.take_left] at x
    rw [drop_part _ _ (by omega),Nat.add_sub_cancel_left,List.drop_left] at y
    exact ⟨x,y⟩
  · rintro ⟨a,b⟩
    have y := List.take_append_drop l.length (seg f i (l.length+r.length))
    rw [take_part _ _ (by omega),drop_part _ _ (by omega),Nat.add_sub_cancel_left,a,b] at y
    exact y.symm

theorem zeros_iff (f : Seq) (i k : Nat) :
    Matches f i (List.replicate k 0) ↔ Zeroes f i k := by
  induction k generalizing i with
  | zero =>
    exact ⟨fun _ _ _ _ => by omega,fun _ => rfl⟩
  | succ k ih =>
    have z : Matches f i (List.replicate (k+1) 0) ↔
        f i = 0 ∧ Matches f (i+1) (List.replicate k 0) := by
      simp only [Matches,List.length_replicate,seg,List.replicate_succ,List.length_cons,List.cons.injEq]
    rw [z,ih]
    constructor
    · rintro ⟨a,b⟩ j l h
      by_cases r : j=i
      · rw [r]; exact a
      · exact b _ (by omega) (by omega)
    · exact fun h => ⟨h _ (Nat.le_refl _) (by omega),fun j a b => h j (by omega) (by omega)⟩

theorem combine (a : Zeroes f i j) (b : Zeroes f (i+j) k) : Zeroes f i (j+k) := by
  intro x l h
  by_cases q : x < i+j
  · exact a x l q
  · exact b x (by omega) (by omega)

theorem forever (a : Zeroes f i j) (b : ZeroFrom f (i+j)) : ZeroFrom f i := by
  intro x l
  by_cases q : x < i+j
  · exact a x l q
  · exact b x (by omega)

theorem push_zero (a : Zeroes f i j) (b : Later f (i+j)) : Later f i := by
  rcases b with y|⟨k,l,u,v⟩
  · exact Or.inl (forever a y)
  · exact Or.inr ⟨j+k,by omega,combine a u,by rw [← Nat.add_assoc]; exact v⟩

theorem block_case (m0 : m ≠ 2) :
    Matches f i (run m d) ↔ Block f i ∧ Zeroes f (i+5) (if d=1 then 19 else 21) := by
  rw [run,ite_eq_right m0,break_word,zeros_iff]; rfl

theorem run_length (m0 : m ≠ 2) (d : Nat) :
    (run m d).length = 5+(if d=1 then 19 else 21) := by
  rw [run,ite_eq_right m0,List.length_append,List.length_replicate]; rfl

theorem from_trail (e : Trail f m i) :
    (m=2 → Later f i) ∧ (m≠2 → Placement f i) := by
  induction e with
  | done z => exact ⟨fun _ => Or.inl z,fun h => (h rfl).elim⟩
  | @push m d i a h _ ih =>
    constructor
    · intro z
      subst m
      have q : Zeroes f i 1 := (zeros_iff f i 1).mp h
      by_cases v : d=2
      · exact push_zero q (ih.1 v)
      · exact Or.inr ⟨1,by decide,q,ih.2 v⟩
    · intro z
      obtain ⟨b,g⟩ := (block_case z).mp h
      rw [run_length z,← Nat.add_assoc] at ih
      by_cases v : d=2
      · subst d
        have w : Later f (i+5+21) := ih.1 rfl
        rcases w with last|⟨k,l,u,v⟩
        · exact Placement.last b (forever g last)
        · exact Placement.more (k:=21+k) b (by omega) (combine g u)
            (by rw [← Nat.add_assoc]; exact v)
      · exact Placement.more b (by split <;> omega) g (ih.2 v)

#print axioms FourPhase.Strip.break_word
#print axioms FourPhase.Strip.from_trail
end FourPhase.Strip
