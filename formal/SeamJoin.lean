import SeamExterior
import SeamSeven

namespace DecimalSeam
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
set_option exponentiation.threshold 560000
variable {x y j k i n m p t u v d r : Nat}

open DecimalExtension (Sheet cell edge warning)
open DecimalSignal (Aligned)

/-- An infinite history through a fixed depth. Its first row specifies
*all* the sums, including those after the checked interval. -/
structure Pinned (x j k : Nat) (S : Sheet) : Prop where
  start : ∀ r, S.Q 0 r=Middle.pair ten x r
  left : ∀ t, edge S t
  seam : ∀ t, letter S t j (code t)
  checks : ∀ t r, r<j+k → cell S t r
  flags : ∀ t, warning S t 3 ∨ warning S t 9

/-- The obstruction needs no periodicity of the seven new columns,
and neither the initial sums nor the outer conditions. -/
theorem obstruction (S : Sheet) (j : Nat)
    (m : ∀ t, letter S t j (code t))
    (c : ∀ t r, j≤r → r<j+7 → cell S t r) : False :=
  Seven.impossible S 29 j (fun t _ => ⟨m (29+t),c (29+t)⟩)

namespace Bytes

def join (f : Nat → Bool) : Sheet where
  D t := (Six.strip f).D t
  G t j := if j<depth then wire (round (t%53)) j else (Six.strip f).G t (j-depth)
  Q t j := if j<depth then lane (initial (t%53)) j else
    if j<depth+6 then (Six.strip f).Q t (j-depth)
    else if t=0 then Middle.pair ten value j else 0

variable {f g : Nat → Bool}

theorem start (f : Nat → Bool) (j : Nat) :
    (join f).Q 0 j=Middle.pair ten value j := by
  simp only [join]
  split
  · exact at_input (by assumption)
  split
  · have e := interior (f (0/53)) (k:=j-depth) (by omega)
    rw [show depth+(j-depth)=j by omega] at e
    exact e
  simp

theorem left (f : Nat → Bool) (t : Nat) : edge (join f) t := by
  simp only [edge,join,show 0<depth by decide,show 1<depth by decide,ite_true]
  exact (valid (show t%53<53 by omega)).edge

theorem insideG (h : depth≤j) :
    (join f).G t j=(Six.strip f).G t (j-depth) := by
  simp only [join,Nat.not_lt.mpr h,ite_false]

theorem insideQ (h : depth≤j) (k : j<depth+6) :
    (join f).Q t j=(Six.strip f).Q t (j-depth) := by
  simp only [join,Nat.not_lt.mpr h,k,ite_false,ite_true]

theorem seam (f : Nat → Bool) (t : Nat) : DecimalSeam.letter (join f) t depth (code t) := by
  unfold DecimalSeam.letter
  rw [insideG (Nat.le_refl _),Nat.sub_self]
  exact (Six.stack f t).1

theorem outsideG (h : j≤depth) :
    (join f).G t j=wire (round (t%53)) j := by
  rcases Nat.lt_or_eq_of_le h with r|r
  · simp only [join,r,ite_true]
  rw [r,(valid (show t%53<53 by omega)).seam,
    (seam f t).2,code,code,Nat.mod_mod]

theorem outsideQ (h : j<depth) :
    (join f).Q t j=lane (initial (t%53)) j := by
  simp only [join,h,ite_true]

theorem columns (f : Nat → Bool) (t j : Nat) (h : j<depth+6) : cell (join f) t j := by
  unfold cell
  by_cases e : j<depth
  · rw [outsideG (by omega : j≤depth),outsideG e,outsideQ e,outsideQ e,
      show (t+1)%53=(t%53+1)%53 by omega]
    exact (valid (by omega : t%53<53)).cells j e
  rw [insideG (by omega : depth≤j),insideG (by omega : depth≤j+1),insideQ (by omega) h,
    insideQ (by omega) h,show j+1-depth=j-depth+1 by omega]
  exact (Six.stack f t).2.1 _ (by omega)

theorem visible (t : Nat) (p : t<53) :
    ¬Aligned (radix (code t)) (wire (round t) 3) ∨
    ¬Aligned (radix (code t)) (wire (round t) 9) := by
  have s : (List.range 53).all (fun i =>
    decide (¬Aligned (radix (code i)) (wire (round i) 3) ∨
      ¬Aligned (radix (code i)) (wire (round i) 9)))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp s _ (List.mem_range.mpr p))

theorem build (f : Nat → Bool) (h : k≤6) : Pinned value depth k (join f) := by
  refine ⟨start f,left f,seam f,fun t j a => columns f t j (by omega),?_⟩
  intro t
  unfold warning
  rw [outsideG (by decide : 3≤depth),outsideG (by decide : 9≤depth)]
  exact visible _ (by omega : t%53<53)

theorem encode (f : Nat → Bool) (i : Nat) :
    (join f).G (53*i+43) (depth+6)=gate 1 ↔ f i=true := by
  rw [insideG (by omega),Nat.add_sub_cancel_left]
  exact Six.bit f i

theorem injective (h : ∀ t, (join f).G t (depth+6)=(join g).G t (depth+6)) : f=g := by
  funext i
  have e := encode f i
  rw [h,encode g] at e
  exact Bool.eq_iff_iff.mpr e.symm

theorem threshold : (∃ S, Pinned value depth k S) ↔ k≤6 := by
  constructor
  · rintro ⟨S,h⟩
    by_cases e : k≤6
    · exact e
    exact False.elim (obstruction S depth h.seam (fun t j _ z => h.checks t j (by omega)))
  exact fun e => ⟨_,build (fun _ => false) e⟩

end Bytes

end DecimalSeam
