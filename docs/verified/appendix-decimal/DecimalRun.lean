import DecimalEdges

/-!
The ordinary fixed-ends single-run model. The finite ends may be empty,
and their lengths need not agree. Words are written high digit first.
Only one sufficiently long identity per phase is required.
-/
namespace FourPhase
open Coded

structure Shape where
  high : Int → Decimal
  low : Int → Decimal
  digit : Int → Fin 10
  bound : Nat
  short : ∀ t, (high t).length ≤ bound ∧ (low t).length ≤ bound

namespace Shape
variable (a : Shape) (t : Int) {p g : Nat}

def word (t : Int) (k : Nat) : Decimal :=
  a.high t ++ (List.replicate k (a.digit t) ++ a.low t)

def fill (w : Decimal) (d : Fin 10) (j : Nat) :=
  if j < w.length then atPos w j else d.val

def phases (p : Nat) : Prop :=
  ∀ t, a.high (t+p) = a.high t ∧ a.low (t+p) = a.low t ∧ a.digit (t+p) = a.digit t

/-- One actual reverse-and-add transition between canonical words.
    The lower bound ensures that the padded exterior is unambiguous. -/
def Instance (t : Int) (δ k l : Nat) : Prop :=
  2*(a.bound+3) ≤ k ∧ 2*(a.bound+3) ≤ l ∧
    0 < lead (a.word t k) ∧ 0 < lead (a.word (t+1) l) ∧
    (a.word (t+1) l).length = (a.word t k).length + δ ∧
    value (a.word t k) + Ordinary.rev 10 (value (a.word t k)) = value (a.word (t+1) l)

def Returns (p g : Nat) : Prop :=
  0 < p ∧ a.phases p ∧ ∃ δ : Int → Nat, (∀ t, δ t ≤ 1) ∧
    (∀ t, Ends.count δ t p = g) ∧ ∀ t, ∃ k l, a.Instance t (δ t) k l

theorem fill_ok (u v : Decimal) (d : Fin 10) {k j : Nat} (h : j < k) :
    atPos (u ++ (List.replicate k d ++ v)) j = fill u d j := by
  unfold fill atPos
  by_cases m : j < u.length
  · rw [List.getElem?_append_left m,ite_eq_left m]
  · rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by simp;omega),
      List.getElem?_replicate,ite_eq_left (by omega),ite_eq_right m]
    rfl

theorem word_edges {k j : Nat} (h : j < k) :
    atPos (a.word t k).reverse j = fill (a.low t).reverse (a.digit t) j ∧
      atPos (a.word t k) j = fill (a.high t) (a.digit t) j := by
  simp only [word,List.reverse_append,List.reverse_replicate,List.append_assoc]
  exact ⟨fill_ok _ _ _ h,fill_ok _ _ _ h⟩

theorem leading (h : a.Returns p g) : 0 < fill (a.high t) (a.digit t) 0 := by
  obtain ⟨δ,_,_,f⟩ := h.2.2
  obtain ⟨k,l,b,_,c,_⟩ := f t
  rw [←(a.word_edges t (k:=k) (j:=0) (by omega)).2]
  have eq (w : Decimal) : atPos w 0 = lead w := by cases w <;> rfl
  rwa [eq]

def ends (h : a.Returns p g) : Ends where
  x := fun t => fill (a.low t).reverse (a.digit t)
  y := fun t => fill (a.high t) (a.digit t)
  d := fun t => (a.digit t).val
  w := a.bound
  high := fun t => a.leading t h
  constant := by
    intro t j b
    have := a.short t
    simp only [fill,List.length_reverse]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨rfl,rfl⟩

theorem shows (h : a.Returns p g) {k : Nat} (b : 2*(a.bound+3) ≤ k)
    (canon : 0 < lead (a.word t k)) : (a.ends h).Fits t (value (a.word t k)) := by
  have x : dec (value (a.word t k)) = (a.word t k).reverse :=
    (correct (by decide) _ canon).2
  unfold Ends.Fits
  rw [x,List.reverse_reverse,List.length_reverse]
  constructor
  · change 2*(a.bound+3) ≤ _
    simp only [word,List.length_append,List.length_replicate]
    omega
  · intro j hj
    change j ≤ a.bound+2 at hj
    exact a.word_edges t (by omega)

theorem to_ends (h : a.Returns p g) : (a.ends h).Returns p g := by
  have period := h.2.1
  refine ⟨h.1,?_,?_,?_⟩
  · intro t j
    change fill (a.low (t+p)).reverse (a.digit (t+p)) j = fill _ _ _
    rw [(period t).2.1,(period t).2.2]
  · intro t j
    change fill (a.high (t+p)) (a.digit (t+p)) j = fill _ _ _
    rw [(period t).1,(period t).2.2]
  · obtain ⟨δ,b,count,steps⟩ := h.2.2
    let k := fun t => Classical.choose (steps t)
    have pair (t : Int) : ∃ l, a.Instance t (δ t) (k t) l := Classical.choose_spec (steps t)
    let l := fun t => Classical.choose (pair t)
    have step (t : Int) : a.Instance t (δ t) (k t) (l t) := Classical.choose_spec (pair t)
    refine ⟨fun t => value (a.word t (k t)),δ,⟨?_,?_,b,?_⟩,count⟩
    · intro t
      exact a.shows t h (step t).1 (step t).2.2.1
    · intro t
      have e : next (value (a.word t (k t))) = value (a.word (t+1) (l t)) :=
        (step t).2.2.2.2.2
      rw [e]
      exact a.shows _ h (step t).2.1 (step t).2.2.2.1
    · intro t
      obtain ⟨_,_,f,u,v,z⟩ := step t
      unfold next dec
      rw [z,(correct (by decide) _ f).2,(correct (by decide) _ u).2,
        List.length_reverse,List.length_reverse]
      exact v

/-- A decimal return around one growing constant digit run needs at
    least one overflow in four steps on average. At equality the total
    growth must be a multiple of nine, so the period is a multiple of 36. -/
theorem rate (h : a.Returns p g) : p ≤ 4*g ∧ (p = 4*g → 9 ∣ g ∧ 36 ∣ p) := by
  have v := Ends.growth_limit (a.to_ends h)
  refine ⟨v.1, fun e => ?_⟩
  have := v.2 e
  omega

theorem no_48 : ¬ a.Returns 48 12 :=
  fun h => Ends.no_48 _ (a.to_ends h)

#print axioms FourPhase.Shape.to_ends
#print axioms FourPhase.Shape.rate
#print axioms FourPhase.Shape.no_48
end Shape
end FourPhase
