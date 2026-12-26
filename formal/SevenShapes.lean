import SevenObstruction

/-!
Even one link per time between sufficiently long words would contradict
the window bound. Link lengths can vary freely and need not coincide at
a shared phase. A periodic family is a special case.
-/
namespace Seven
open Coded

structure Shape where
  front : Nat → Septenary
  back : Nat → Septenary
  digit : Nat → Fin 7
  bound : Nat
  short : ∀ t, (front t).length ≤ bound ∧ (back t).length ≤ bound

namespace Shape
variable (a : Shape) (t : Nat)

def word (t k : Nat) : Septenary :=
  a.front t ++ (List.replicate k (a.digit t) ++ a.back t)

def fill (w : Septenary) (d : Fin 7) (j : Nat) :=
  if j < w.length then atPos w j else d.val

def shows (t k : Nat) : Prop :=
  a.bound+2 ≤ k ∧ 0 < lead (a.word t k)

def Link (t : Nat) : Prop :=
  ∃ k l, a.shows t k ∧ a.shows (t+1) l ∧
    next (value (a.word t k)) = value (a.word (t+1) l)

def Returns (p : Nat) : Prop :=
  0 < p ∧ (∀ t, a.front (t+p) = a.front t ∧ a.back (t+p) = a.back t ∧
    a.digit (t+p) = a.digit t) ∧ ∀ t, t < p → a.Link t

theorem fill_ok (u v : Septenary) (d : Fin 7) {k j : Nat} (h : j < k) :
    atPos (u ++ (List.replicate k d ++ v)) j = fill u d j := by
  unfold fill atPos Middle.atPos
  by_cases m : j < u.length
  · rw [List.getElem?_append_left m,ite_eq_left m]
  · rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by simp;omega),
      List.getElem?_replicate,ite_eq_left (by omega),ite_eq_right m]
    rfl

theorem edges {k j : Nat} (ok : a.shows t k) (small : j ≤ a.bound+1) :
    low (value (a.word t k)) j = fill (a.back t).reverse (a.digit t) j ∧
    high (value (a.word t k)) j = fill (a.front t) (a.digit t) j := by
  have h : j < k := by have := ok.1; omega
  have x : digits base (value (a.word t k)) = (a.word t k).reverse :=
    (correct (by decide) _ ok.2).2
  rw [low,high,Middle.low,Middle.high,x,List.reverse_reverse]
  simp only [word,List.reverse_append,
    List.reverse_replicate,List.append_assoc]
  exact ⟨fill_ok _ _ _ h,fill_ok _ _ _ h⟩

theorem aligned {k : Nat} (ok : a.shows t k) :
    Aligned a.bound (value (a.word t k)) := by
  have x : digits base (value (a.word t k)) = (a.word t k).reverse :=
    (correct (by decide) _ ok.2).2
  constructor
  · rw [width,Middle.width,x,List.length_reverse]
    have := ok.1
    simp only [word,List.length_append,List.length_replicate]
    omega
  · intro j h s
    have := a.short t
    rw [(a.edges t ok s).1,(a.edges t ok s).2,(a.edges t ok (j:=a.bound) (by omega)).1]
    simp only [fill,List.length_reverse]
    split <;> try omega
    split <;> try omega
    split <;> try omega

theorem impossible (h : ∀ t, a.Link t) : False := by
  let k := fun t => Classical.choose (h t)
  have pair (t : Nat) : ∃ l, a.shows t (k t) ∧ a.shows (t+1) l ∧
      next (value (a.word t (k t))) = value (a.word (t+1) l) := Classical.choose_spec (h t)
  let l := fun t => Classical.choose (pair t)
  have step (t : Nat) : a.shows t (k t) ∧ a.shows (t+1) (l t) ∧
      next (value (a.word t (k t))) = value (a.word (t+1) (l t)) := Classical.choose_spec (pair t)
  have w : Window a.bound (11*a.bound+3) (fun t => value (a.word t (k t))) := by
    refine ⟨fun t _ => a.aligned t (step t).1,?_⟩
    intro t _ j hj
    rw [(step t).2.2]
    have x := a.edges (t+1) (step t).2.1 hj
    have y := a.edges (t+1) (step (t+1)).1 hj
    exact ⟨x.1.trans y.1.symm,x.2.trans y.2.symm⟩
  have := window_bound w
  omega

end Shape

theorem no_return (a : Shape) (p : Nat) : ¬ a.Returns p := by
  intro ret
  obtain ⟨pos,per,h⟩ := ret
  have repeat_word (t k : Nat) : a.word (t+p) k = a.word t k := by
    unfold Shape.word
    rw [(per t).1,(per t).2.1,(per t).2.2]
  apply a.impossible
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases s : t < p
    · exact h t s
    have v := ih (t-p) (by omega)
    obtain ⟨k,l,b,c,d⟩ := v
    refine ⟨k,l,⟨b.1,?_⟩,⟨c.1,?_⟩,?_⟩
    · rw [← show t-p+p = t by omega,repeat_word]
      exact b.2
    · rw [show t+1 = t-p+1+p by omega,repeat_word]
      exact c.2
    · have u := repeat_word (t-p) k
      have w := repeat_word (t-p+1) l
      rw [show t-p+p = t by omega] at u
      rw [show t-p+1+p = t+1 by omega] at w
      rw [u,w]; exact d

#print axioms Seven.Shape.impossible
#print axioms Seven.no_return
end Seven
