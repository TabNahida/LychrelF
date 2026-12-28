import DecimalFrame
import MarkerBudget

/-!
A family with a false prediction at step seven, even when both
one-step restrictions are retained. The guaranteed delay grows
without bound with the number of copies.
-/
namespace DecimalGap
open Guard.Budget (ten)
open Middle (next upper pair width)
open DecimalDelay
open Ordinary (orbit rev)
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

def seed : Frame := ⟨1, [15,7,14,1,0,10,4,2,0,1], [15,7,0,18,0,18,0]⟩

def finish (f : Frame) : Prop := f.lead = 2 ∧ f.tile = List.replicate 10 18
instance (f : Frame) : Decidable (finish f) := by unfold finish; infer_instance

/-- Check all carry paths. A possible final match must be trapped. -/
def inspect : Nat → List Nat → Frame → Bool
  | 0, past, f => [0,1].all fun b =>
    let z := compute f b
    decide (works f b z) && decide (finish z.dest) &&
      (decide (z.units ≠ z.heads) || trapped.contains (past ++ [z.key b]))
  | t+1, past, f => [0,1].all fun b =>
    let z := compute f b
    decide (works f b z) && decide (z.units ≠ z.heads) &&
      inspect t (past ++ [z.key b]) z.dest

theorem checked : inspect 6 [] seed = true := by decide +kernel

def ends (x m : Nat) := ∃ f, finish f ∧ seen x (size m) = write f m

theorem inspect_ok {t m x : Nat} {past : List Nat} {f : Frame}
    (ok : inspect t past f = true) (p : 0 < x) (more : 0 < m)
    (q : seen x (size m) = write f m)
    (free : past ++ history x (size m) (t+1) ∉ trapped) :
    guard x (t+1) ∧ ends (orbit 10 x (t+1)) m := by
  induction t generalizing x past f with
  | zero =>
    let b := upper ten x (size m)
    let z := compute f b
    rw [inspect,List.all_eq_true] at ok
    have fact := ok b (by simpa [b] using Middle.bit ten (n:=x) (j:=size m))
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at fact
    obtain ⟨⟨s,e⟩,h⟩ := fact
    have tag0 := tag_eq s p q (b:=b) rfl
    rw [history,history,tag0] at free
    have diff := h.resolve_right free
    have got := output p (size m)
    rw [q] at got
    have step := move s more
    refine ⟨?_,z.dest,e,got.1.symm.trans step.1⟩
    intro i hi le
    rw [show i=1 by omega]
    exact got.2 (step.2.mpr diff)
  | succ t ih =>
    let b := upper ten x (size m)
    let z := compute f b
    rw [inspect,List.all_eq_true] at ok
    have fact := ok b (by simpa [b] using Middle.bit ten (n:=x) (j:=size m))
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fact
    obtain ⟨⟨s,diff⟩,h⟩ := fact
    have tag0 := tag_eq s p q (b:=b) rfl
    rw [history,tag0,←List.singleton_append,←List.append_assoc] at free
    have got := output p (size m)
    rw [q] at got
    have step := move s more
    have tail := ih h (x:=next 10 x) (by unfold next; omega)
      (got.1.symm.trans step.1) free
    refine ⟨?_,by rw [shift]; exact tail.2⟩
    intro i hi le
    cases i with
    | zero => omega
    | succ i =>
      rw [shift]
      by_cases a : i = 0
      · subst i; exact got.2 (step.2.mpr diff)
      exact tail.1 i (by omega) (by omega)

theorem seven {m x : Nat} (p : 0 < x) (more : 0 < m)
    (q : seen x (size m) = write seed m) :
    guard x 7 ∧ ends (orbit 10 x 7) m := by
  apply inspect_ok checked p more q
  exact impossible p (size m)

theorem read_block (f : Nat → Nat) (k j i : Nat) (h : j < k) :
    (block f i k)[j]? = some (f (i+j)) := by
  induction k generalizing j i with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [block,List.getElem?_cons_succ,ih _ _ (by omega),
          show i + 1 + j = i + j.succ by omega]

theorem nines (m : Nat) :
    copies (List.replicate 10 18) m = List.replicate (10*m) 18 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [copies,ih,Nat.mul_succ]
    rfl

theorem band {x m : Nat} (more : 0 < m) (h : ends x m) :
    Maximum.score ten x = 1 ∧ Marker.Band ten x 1 (10*m) 0 := by
  obtain ⟨f,⟨a,b⟩,q⟩ := h
  rw [write,a,b,nines] at q
  have get (j : Nat) (hj : j ≤ 10*m) :=
    read_block (pair ten x) (size m) j 0 (by unfold size; omega)
  have first := get 0 (by omega)
  rw [←seen,q,List.getElem?_cons_zero,Nat.zero_add] at first
  have high (i : Nat) (l : 1 ≤ i) (r : i ≤ 10*m) : pair ten x i = 18 := by
    obtain _|i := i
    · omega
    have g := get (i+1) r
    rw [←seen,q,List.getElem?_cons_succ,List.getElem?_append_left
      (by rw [List.length_replicate]; omega),List.getElem?_replicate,
      ite_eq_left (by omega),Nat.zero_add] at g
    exact (Option.some.inj g).symm
  constructor
  · rw [Maximum.score,←Option.some.inj first]; rfl
  apply Marker.full_band ten _ high
  by_cases bad : 10*m < width ten x
  · exact bad
  have z := Guard.Budget.zeros x (10*m) (by omega)
  have a := high (10*m) (by omega) (by omega)
  unfold pair at a
  omega

theorem delay {m x : Nat} (p : 0 < x) (more : 0 < m)
    (q : seen x (size m) = write seed m) :
    guard x ((40*m+14)/3) := by
  obtain ⟨early,h⟩ := seven p more q
  obtain ⟨score,s⟩ := band more h
  intro i hi le
  by_cases z : i ≤ 7
  · exact early _ hi z
  let t := i-8
  have limit : 3*t+10 ≤ 40*m := by unfold t; omega
  rw [show i = 7+(t+1) by unfold t; omega,Middle.shift]
  apply Marker.Band.last ten (r:=4) (by decide) (by decide) (by decide) s
    (by decide) (by omega)
  have rate := Maximum.growth ten (by decide) (Ordinary.increasing ten p 7).1 t
  rw [score] at rate
  unfold Marker.Budget
  omega

#print axioms DecimalGap.delay
end DecimalGap
