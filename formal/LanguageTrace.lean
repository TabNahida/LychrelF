import LanguagePeel

namespace DecimalLanguage
open Coded
open DecimalStrip (Gate Cell ten W O cut factor)
set_option maxHeartbeats 1600000
variable {d i j k m n x : Nat} {s t : Gate}

abbrev Flags := Nat → Prop
abbrev Cuts := Nat → Gate
abbrev Scale := Nat → Nat
abbrev Rows := Nat → Word10

structure PairDigits where
  lo : Nat → Fin 10
  hi : Nat → Fin 10

def PairDigits.fit (a : PairDigits) (n : Nat) (d : Scale) (s t : Cuts) :=
  ∀ i, i<n → Cell (d i) (s i) (t i) ((a.lo i).val+(a.hi i).val)
    (a.hi (i+1)).val (a.lo (i+1)).val

def PairDigits.mark (a : PairDigits) (ok : Flags) : Flags :=
  fun i => ok i ∧ a.lo (i+1)=a.hi (i+1)

def PairDigits.put (a : PairDigits) (u : Rows) : Rows :=
  fun i => wrap (a.lo i) (a.hi i) (u i)

/-- The end check uses the entire remaining word at each time.
    Only the initial such word is restricted to zero or one digit. -/
structure Real (n : Nat) (target : Flags) (d : Scale) (s : Cuts)
    (ok : Flags) (out : Prop) (u : Rows) : Prop where
  leading : out → ∀ i, i≤n → 0 < lead (u i).reverse
  law : ∀ i, i<n → MiddleStep (d i) (s i) (u i) (u (i+1))
  test : ∀ i, i<n → (target i ↔ ok i ∧ u (i+1)=(u (i+1)).reverse)

inductive Path (n : Nat) (target : Flags) (d : Scale) :
    Cuts → Flags → Prop → Prop
  | center {s ok out u} (ready : Real n target d s ok out u)
      (small : (u 0).length ≤ 1) : Path n target d s ok out
  | column {s t ok out} (a : PairDigits)
      (head : out → ∀ i, i≤n → 0 < (a.hi i).val)
      (bound : ∀ i, i<n → (t i).good (d i))
      (legal : a.fit n d s t)
      (keep : ∀ i, i<n → target i → a.mark ok i)
      (inside : Path n target d t (a.mark ok) False) :
      Path n target d s ok out

variable {D : Scale} {s0 s1 : Cuts} {good bits : Flags} {out : Prop} {u : Rows}

theorem trim_iff {a : PairDigits} (legal : a.fit n D s0 s1)
    (head : out → ∀ i, i≤n → 0 < (a.hi i).val) :
    Real n bits D s0 good out (a.put u) ↔ Real n bits D s1 (a.mark good) False u := by
  have r (i : Nat) (h : i<n) := peel (u i) (u (i+1))
    (a.lo i) (a.hi i) (a.lo (i+1)) (a.hi (i+1)) (legal i h)
  constructor
  · intro p
    refine ⟨False.elim, fun i h => (r i h).mp (p.law i h), ?_⟩
    intro i h
    rw [p.test i h]
    simp only [PairDigits.put,pal_wrap,PairDigits.mark,and_assoc]
  · intro p
    refine ⟨?_, fun i h => (r i h).mpr (p.law i h), ?_⟩
    · intro e i h
      rw [PairDigits.put,wrap_lead]
      exact head e i h
    intro i h
    rw [p.test i h]
    simp only [PairDigits.put,pal_wrap,PairDigits.mark,and_assoc]

theorem restore (p : Path n bits D s0 good out) :
    ∃ u, Real n bits D s0 good out u := by
  induction p with
  | center r _ => exact ⟨_,r⟩
  | column a head bound legal keep inside ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨a.put u,(trim_iff legal head).mpr hu⟩

def initial : Cuts := fun _ => ⟨1,0⟩
def empty : Flags := fun _ => True
def describes (x n : Nat) (bits : Flags) : Prop :=
  0<x ∧ ∀ i, i<n → (bits i ↔ O x (i+1) = Ordinary.rev 10 (O x (i+1)))

theorem realizes (p : Path n bits D initial empty True) :
    ∃ x, describes x n bits := by
  obtain ⟨u,r⟩ := restore p
  let f : Nat → Nat := fun i => fromLow (u i)
  have digit (i : Nat) (h : i≤n) : digits ten (f i)=u i :=
    (fromLow_correct ten _ (r.leading trivial i h)).2
  have track : ∀ i, i≤n → O (f 0) i=f i := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro lt
      change O (f 0) i + Ordinary.rev 10 (O (f 0) i) = f (i+1)
      rw [ih (by omega),Ordinary.reversal ten,digit i (by omega)]
      have e := (r.law i lt).2
      simp only [initial,Nat.add_zero,Nat.one_mul] at e
      unfold f value
      omega
  refine ⟨f 0,?_,?_⟩
  · have h := r.leading trivial 0 (by omega)
    have l := (fromLow_correct ten _ h).1
    change 0 < fromLow _
    suffices 0 < (u 0).length by omega
    by_cases g : 0 < (u 0).length
    · exact g
    have z : u 0 = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [z,lead] at h
  intro i h
  rw [track _ h, Ordinary.palindrome ten, digit _ h,r.test _ h]
  simp [empty]

end DecimalLanguage
